import Mazurkiewicz.Mixed.Proof.ExclDefs
import Mazurkiewicz.Mixed.Proof.Prefix

/-!
# Mixed with exclusive accesses: the scheduler facts that follow from the definitions

* `ModelX.mem_availM_iff'`, `ModelX.mem_availM_of_nextP`, `ModelX.nextP_eq_none_iff`: as for
  `Model` (`Model.mem_availM_iff'`, `Model.mem_availM_of_nextP`, `Model.nextP_eq_none_iff`).
* `nextEv_congr_thread`: the next event of a thread depends only on the events of that thread
  and their sources (the trace and count part of `availM_stable`).
* `schedSel_nextP`, `schedSel_nextE`: both schedulers satisfy the selection contract;
  `nextE_eq_none_iff`; `SchedSel.nextEv_of_next`.
* `availM_add_other`, `availM_addAt_other`: availability of the other threads after an addition.
* `stepE_iff_stepX_of_no_ex`: without exclusive accesses the search with the mate rule is `StepX`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

namespace ModelX

variable {M : ModelX Q} {P : Program Q}

/-- `Model.mem_availM_iff'` for `ModelX` (the same proof; `ModelX` is a separate structure). -/
theorem mem_availM_iff' {G : Graph Q} {e : Ev Q} :
    e ∈ M.availM P G ↔ ∃ t ∈ P.threads, P.nextEv G t = some e ∧ M.Usable G e := by
  unfold availM
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨t, ht, h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨t, ht, Option.filter_eq_some_iff.mpr ⟨h1, ?_⟩⟩
    exact @decide_eq_true _ (Classical.propDecidable _) h2

/-- `Model.mem_availM_of_nextP` for `ModelX`. -/
theorem mem_availM_of_nextP {G : Graph Q} {e : Ev Q} (h : M.nextP P G = some e) :
    e ∈ M.availM P G := List.mem_of_mem_head? h

/-- `Model.nextP_eq_none_iff` for `ModelX`. -/
theorem nextP_eq_none_iff {G : Graph Q} : M.nextP P G = none ↔ M.FullM P G :=
  List.head?_eq_none_iff

end ModelX

/-- The next event of thread `t` depends only on the events of `t` and their sources (stated
apart in `availM_stable` and `Pfx.eq_nextEv`, there inside their proofs). -/
theorem nextEv_congr_thread {P : Program Q} {G G' : Graph Q} {t : Tid}
    (hev : ∀ x : Ev Q, x.tid = t → (x ∈ G.events ↔ x ∈ G'.events))
    (hrn : ∀ x ∈ G.events, x.tid = t → G.rf x = G'.rf x ∧ G.mrf x = G'.mrf x ∧ G.nd x = G'.nd x) :
    P.nextEv G' t = P.nextEv G t := by
  have hcnt : G'.cnt t = G.cnt t := by
    unfold Graph.cnt
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hev x h2).mpr h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hev x h2).mp h1, h2⟩⟩
  have htr : G'.trace P.init t = G.trace P.init t := by
    unfold Graph.trace
    rw [hcnt]
    refine traceBefore_congr fun j _ => (retAt_congr (fun y h1 _ => hev y h1)
      (fun y hy h1 _ => hrn y hy h1)).symm
  unfold Program.nextEv
  rw [htr, hcnt]

section Sched

variable {M : ModelX Q} {R : Program Q} {pend : Graph Q → Ev Q → Prop}
  {next : Graph Q → Option (Ev Q)}

/-- `nextP` satisfies the selection contract with no write that must go first. -/
theorem schedSel_nextP (M : ModelX Q) (R : Program Q) :
    SchedSel M R (fun _ _ => False) (M.nextP R) where
  avail _ _ h := ModelX.mem_availM_of_nextP h
  none_iff _ := ModelX.nextP_eq_none_iff
  pend_write _ _ h := h.elim
  pend_avail _ _ h := h.elim
  pend_first _ h := by obtain ⟨_, h⟩ := h; exact h.elim
  else_first _ _ := rfl

/-- Freshness and program agreement of the chosen event. -/
theorem SchedSel.nextEv_of_next (hS : SchedSel M R pend next) {G : Graph Q} {e : Ev Q}
    (h : next G = some e) : R.nextEv G e.tid = some e ∧ e.idx = G.cnt e.tid := by
  obtain ⟨t, -, hn, -⟩ := ModelX.mem_availM_iff'.mp (hS.avail G e h)
  have het : e.tid = t := nextEv_tid hn
  rw [het]
  exact ⟨hn, het ▸ R.idx_of_nextEv hn⟩

end Sched

section Mates

variable {M : ModelX Q} {P : XProg Q}

/-- The write of a prospective pair is usable. -/
theorem mem_availM_of_mate {G : Graph Q} {r w : Ev Q} (h : P.Mate G r w) :
    w ∈ M.availM P.toProgram G := by
  obtain ⟨-, -, -, ht, hn, -, hW, -⟩ := h
  exact ModelX.mem_availM_iff'.mpr ⟨r.tid, ht, hn, Or.inl fun hB => hW.not_isRecv hB.isRecv⟩

theorem mem_mates {G : Graph Q} {w : Ev Q} : w ∈ P.mates G ↔ ∃ r, P.Mate G r w := by
  unfold XProg.mates
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, -, h⟩
    obtain ⟨-, h2⟩ := Option.filter_eq_some_iff.mp h
    exact @of_decide_eq_true _ (Classical.propDecidable _) h2
  · rintro ⟨r, hm⟩
    refine ⟨r.tid, hm.2.2.2.1, Option.filter_eq_some_iff.mpr ⟨hm.2.2.2.2.1, ?_⟩⟩
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨r, hm⟩

theorem nextE_of_mates_nil {G : Graph Q} (h : P.mates G = []) :
    M.nextE P G = M.nextP P.toProgram G := by
  unfold ModelX.nextE
  rw [h]
  rfl

/-- The scheduler with the mate rule has no next event iff the graph is full. -/
theorem nextE_eq_none_iff {G : Graph Q} : M.nextE P G = none ↔ M.FullM P.toProgram G := by
  rw [← ModelX.nextP_eq_none_iff]
  cases hm : P.mates G with
  | nil => rw [nextE_of_mates_nil hm]
  | cons w l =>
    have hw : w ∈ P.mates G := hm ▸ List.mem_cons_self
    obtain ⟨r, hr⟩ := mem_mates.mp hw
    have hav := mem_availM_of_mate (M := M) hr
    unfold ModelX.nextE
    rw [hm]
    simp only [List.head?_cons, Option.some_or, reduceCtorEq, false_iff]
    unfold ModelX.nextP
    intro h
    rw [List.head?_eq_none_iff] at h
    rw [h] at hav
    exact List.not_mem_nil hav

/-- `nextE` satisfies the selection contract with the writes of the prospective pairs. -/
theorem schedSel_nextE :
    SchedSel M P.toProgram (fun G w => ∃ r, P.Mate G r w) (M.nextE P) where
  avail G e h := by
    unfold ModelX.nextE at h
    cases hm : P.mates G with
    | nil =>
      rw [hm] at h
      exact ModelX.mem_availM_of_nextP h
    | cons w l =>
      rw [hm] at h
      simp only [List.head?_cons, Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨r, hr⟩ := mem_mates.mp (hm ▸ List.mem_cons_self : w ∈ P.mates G)
      exact mem_availM_of_mate hr
  none_iff _ := nextE_eq_none_iff
  pend_write _ _ h := by obtain ⟨_, h⟩ := h; exact h.2.2.2.2.2.2.1
  pend_avail _ _ h := by obtain ⟨_, h⟩ := h; exact mem_availM_of_mate h
  pend_first G h := by
    obtain ⟨w, hw⟩ := h
    cases hm : P.mates G with
    | nil => exact absurd (hm ▸ mem_mates.mpr hw) List.not_mem_nil
    | cons w₀ l =>
      refine ⟨w₀, mem_mates.mp (hm ▸ List.mem_cons_self), ?_⟩
      unfold ModelX.nextE
      rw [hm]
      rfl
  else_first G h := by
    cases hm : P.mates G with
    | nil => exact nextE_of_mates_nil hm
    | cons w l =>
      obtain ⟨r, hr⟩ := mem_mates.mp (hm ▸ List.mem_cons_self : w ∈ P.mates G)
      exact absurd ⟨w, r, hr⟩ h

end Mates

/-! ### Availability of the other threads after an addition -/

section Avail

variable {M : ModelX Q} {R : Program Q}

/-- The core of `availM_add_other` and `availM_addAt_other`: `G'` has the events of `G` and `a`,
the same sources on `G`, and the unread sends of `G'` are unread sends of `G` (no new send).
Mirrors `us_of_cons_add` and `exists_src_iff`, which are stated for `Model`. -/
theorem availM_of_ext {G G' : Graph Q} (hG : M.cons G) {a : Ev Q}
    (hev : G'.events = insert a G.events)
    (hrf : ∀ x ∈ G.events, G'.rf x = G.rf x ∧ G'.mrf x = G.mrf x ∧ G'.nd x = G.nd x)
    (hns : ¬ a.IsSend) {e : Ev Q}
    (he : e ∈ M.availM R G') (hne : e.tid ≠ a.tid) : e ∈ M.availM R G := by
  obtain ⟨t, ht, hn', hu⟩ := ModelX.mem_availM_iff'.mp he
  have het : e.tid = t := nextEv_tid hn'
  have hat : a.tid ≠ t := fun h => hne (het.trans h.symm)
  have hn : R.nextEv G t = some e := by
    rw [← hn']
    refine (nextEv_congr_thread (fun x hxt => ?_) (fun x hx _ => ?_)).symm
    · rw [hev, Finset.mem_insert]
      exact ⟨Or.inr, fun h => h.resolve_left fun h' => hat (h' ▸ hxt)⟩
    · obtain ⟨h1, h2, h3⟩ := hrf x hx
      exact ⟨h1.symm, h2.symm, h3.symm⟩
  refine ModelX.mem_availM_iff'.mpr ⟨t, ht, hn, ?_⟩
  rcases hu with hu | ⟨s, hsS, hc⟩
  · exact Or.inl hu
  by_cases hB : e.IsRecvB
  · right
    have hGw := M.wf _ hG
    have hidx : e.idx = G.cnt e.tid := het ▸ R.idx_of_nextEv hn
    rcases M.ext_recvB G e hG hidx hB with h | h
    · exact h
    · exfalso
      have hw := M.wf _ hc
      have h1 : (G'.add e (some (.snd s)) none none).rf e = some (.snd s) := by simp
      have hm := hw.rf_match _ _ h1
      have hsG' : s ∈ G'.events := ((Graph.mem_S _).mp hsS).1
      have hsa : s ≠ a := fun h' => hns (h' ▸ hm.isSend)
      have hsG : s ∈ G.events := by
        rw [hev, Finset.mem_insert] at hsG'
        exact hsG'.resolve_left hsa
      obtain ⟨q, hq, hqs⟩ := h s ((Graph.mem_S _).mpr ⟨hsG, hm.isSend⟩) hm
      have heG : e ∉ G.events := hGw.not_mem_of_idx_eq_cnt hidx
      have hqe : q ≠ e := fun h' => heG (h' ▸ hq)
      have h2 : (G'.add e (some (.snd s)) none none).rf q = some (.snd s) := by
        simp only [add_rf]
        rw [Function.update_of_ne hqe, (hrf q hq).1]
        exact hqs
      exact hqe (hw.rf_once _ _ _ h2 h1)
  · exact Or.inl hB

/-- **Availability after adding an event of another thread** (in place of
`Condpor.Program.avail_of_addMax_ne`, which is false under deferral): a usable event of another
thread was usable before, or the added event is a send and the event is a blocking receive. -/
theorem availM_add_other {G : Graph Q} (hG : M.cons G) {a : Ev Q}
    {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val} (haG : a ∉ G.events)
    {e : Ev Q} (he : e ∈ M.availM R (G.add a src msrc out)) (hne : e.tid ≠ a.tid) :
    e ∈ M.availM R G ∨ (a.IsSend ∧ e.IsRecvB) := by
  by_cases hS : a.IsSend
  · by_cases hB : e.IsRecvB
    · exact Or.inr ⟨hS, hB⟩
    · left
      obtain ⟨t, ht, hn', -⟩ := ModelX.mem_availM_iff'.mp he
      have het : e.tid = t := nextEv_tid hn'
      have hat : a.tid ≠ t := fun h => hne (het.trans h.symm)
      refine ModelX.mem_availM_iff'.mpr ⟨t, ht, ?_, Or.inl hB⟩
      rw [← hn']
      refine (nextEv_congr_thread (fun x hxt => ?_) (fun x hx _ => ?_)).symm
      · simp only [add_events, Finset.mem_insert]
        exact ⟨Or.inr, fun h => h.resolve_left fun h' => hat (h' ▸ hxt)⟩
      · have hxa : x ≠ a := fun h' => haG (h' ▸ hx)
        simp [Function.update_of_ne hxa]
  · left
    refine availM_of_ext hG rfl (fun x hx => ?_) hS he hne
    have hxa : x ≠ a := fun h' => haG (h' ▸ hx)
    simp [Function.update_of_ne hxa]

/-- `availM_add_other` for a write placed at `wp`: a write makes no event usable. -/
theorem availM_addAt_other {G : Graph Q} (hG : M.cons G) {a : Ev Q} (hW : a.IsWrite)
    (haG : a ∉ G.events) {wp : MSrc Q} {e : Ev Q} (he : e ∈ M.availM R (G.addAt a wp))
    (hne : e.tid ≠ a.tid) : e ∈ M.availM R G := by
  refine availM_of_ext hG rfl (fun x hx => ?_) (fun hS => hW.not_isSend hS) he hne
  have hxa : x ≠ a := fun h' => haG (h' ▸ hx)
  simp [Graph.addAt, Function.update_of_ne hxa]

end Avail

/-! ### Conservativity -/

/-- Without exclusive accesses there is no prospective pair. -/
theorem mates_nil_of_no_ex {P : XProg Q} (hno : ∀ t u, P.ex t u = false) (G : Graph Q) :
    P.mates G = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro w hw
  obtain ⟨r, hr⟩ := mem_mates.mp hw
  have h := hr.2.2.1
  unfold XProg.IsEx at h
  rw [hno] at h
  cases h

/-- Without exclusive accesses, the search with the mate rule is the search of `Alg.lean`. -/
theorem stepE_iff_stepX_of_no_ex {P : XProg Q} {tie : Tie Q} (M : Model Q)
    (hno : ∀ t u, P.ex t u = false) {c c' : Config Q} :
    StepE M.toX tie P c c' ↔ StepX M tie P.toProgram c c' := by
  have hn : ∀ G, M.toX.nextE P G = M.nextP P.toProgram G := fun G =>
    nextE_of_mates_nil (mates_nil_of_no_ex hno G)
  constructor
  · intro h
    cases h with
    | nr h => exact .nr ⟨(hn _) ▸ h.1, h.2⟩
    | nrW h1 h2 h3 h4 => exact .nrW (by rw [← hn]; exact h1) h2 h3 h4
    | revS h1 h2 h3 h4 => exact .revS (by rw [← hn]; exact h1) h2 h3 h4
    | revW h1 h2 h3 h4 h5 => exact .revW (by rw [← hn]; exact h1) h2 h3 h4 h5
  · intro h
    cases h with
    | nr h => exact .nr ⟨(hn _).symm ▸ h.1, h.2⟩
    | nrW h1 h2 h3 h4 => exact .nrW (by rw [hn]; exact h1) h2 h3 h4
    | revS h1 h2 h3 h4 => exact .revS (by rw [hn]; exact h1) h2 h3 h4
    | revW h1 h2 h3 h4 h5 => exact .revW (by rw [hn]; exact h1) h2 h3 h4 h5

end Mixed.Pf
