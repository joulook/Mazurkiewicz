import Mazurkiewicz.Mixed.Proof.ExclSound
import Mazurkiewicz.Mixed.Proof.Persist
import Mazurkiewicz.Mixed.Proof.Sched

/-!
# Mixed with exclusive accesses: pending reads, pairs and the insertion order

* `Config.PairOrd`: an event inserted between the read and the write of a completed pair is
  causally before the source of the read, and that source is inserted after the read (it is read
  backward).
* `Config.PendOrd`: there is at most one prospective pair; its read is the last inserted event,
  or it reads from the last inserted event, which every event inserted after the read precedes
  causally.
* `ReachE.pairOrd_pendOrd`: both hold on every reached configuration.
* Corollaries: `pendingE` ((P7') under deferral), `pair_order_between`, `mate_protect_revS`,
  `mate_protect_revW` (a guarded revisit deletes the write of a completed pair only together
  with its read, or the read is the revisited one).
* For every scheduler with the mate rule (`SchedE`): `next_of_mate`, `isWrite_of_next_of_mate`,
  `revisit_mate_eqN`, `StepN.pairOrd_pendOrd`, `ReachN.pairOrd_pendOrd`, `pendingN`,
  `pair_order_betweenN`, `mate_protect_revSN`, `mate_protect_revWN`, `base_excl_coreN`,
  `base_pair_exclN`, `base_mate_exclN`. The rule asks only that some prospective write is
  chosen when there is one. That the chosen event is a write (`isWrite_of_next_of_mate`, used in
  `base_excl_coreN`) needs nothing more; that it is the write of a given prospective pair
  (`next_of_mate`) uses the uniqueness of the prospective pair (`PendOrd`). The statements for
  `nextE` are their instances (`schedE_nextE`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Traces, flags and next events under a change of graph -/

section Congr

variable {G G' : Graph Q} {μ : Loc → Val} {t : Tid}

/-- The trace of thread `t` before index `i` depends only on the events of `t` below `i` and their
sources (`traceBefore_congr` and `retAt_congr`, for a whole prefix of a thread). -/
theorem traceBefore_congr_thread {i : ℕ}
    (h : ∀ y : Ev Q, y.tid = t → y.idx < i → ((y ∈ G.events ↔ y ∈ G'.events) ∧
      (y ∈ G.events → G.rf y = G'.rf y ∧ G.mrf y = G'.mrf y ∧ G.nd y = G'.nd y))) :
    G.traceBefore μ t i = G'.traceBefore μ t i :=
  traceBefore_congr fun j hj => retAt_congr (fun y h1 h2 => (h y h1 (by omega)).1)
    (fun y hy h1 h2 => (h y h1 (by omega)).2 hy)

/-- An event of `G` is the next event of its thread in `G'` when `G'` has exactly the events of
the thread below it and the same trace below it. -/
theorem nextEv_eq_of_exec {R : Program Q} (hE : R.Exec G) {m : Ev Q} (hm : m ∈ G.events)
    (hcnt : G'.cnt m.tid = m.idx)
    (htr : G'.traceBefore R.init m.tid m.idx = G.traceBefore R.init m.tid m.idx) :
    R.nextEv G' m.tid = some m := by
  unfold Program.nextEv Graph.trace
  rw [hcnt, htr, hE m hm]
  rcases m with ⟨t, i, l⟩
  rfl

end Congr

theorem XProg.isEx_congr (P : XProg Q) {G G' : Graph Q} {x : Ev Q}
    (h : G.traceBefore P.init x.tid x.idx = G'.traceBefore P.init x.tid x.idx) :
    P.IsEx G x ↔ P.IsEx G' x := by
  unfold XProg.IsEx
  rw [h]

/-- A causal path out of a read goes through the next event of its thread. -/
theorem Graph.Wf.porf_of_read {G : Graph Q} (hG : G.Wf) {q m z : Ev Q} (hq : q.IsRead)
    (hm : m ∈ G.events) (hmt : m.tid = q.tid) (hmi : m.idx = q.idx + 1) (h : G.porf q z) :
    z = m ∨ G.porf m z := by
  have hstep : ∀ y, G.porfStep q y → y = m ∨ G.po m y := by
    rintro y (hpo | ⟨-, hrf⟩ | ⟨-, hmr⟩)
    · obtain ⟨hqG, hyG, ht, hi⟩ := hpo
      rcases Nat.lt_or_ge (q.idx + 1) y.idx with hlt | hge
      · exact Or.inr ⟨hm, hyG, hmt.trans ht, by omega⟩
      · exact Or.inl (hG.idx_inj y hyG m hm (ht.symm.trans hmt.symm) (by omega))
    · exact absurd (hG.rf_match _ _ hrf).isSend (fun h => hq.not_isSend h)
    · obtain ⟨-, x, -, hx⟩ := hG.mrf_mem _ _ hmr
      exact absurd hx.isWrite (fun h => hq.not_isWrite h)
  rcases TransGen.head'_iff.mp h with ⟨y, hqy, hyz⟩
  rcases hstep y hqy with rfl | hpo
  · rcases reflTransGen_iff_eq_or_transGen.mp hyz with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr h'
  · exact Or.inr (TransGen.head' (Or.inl hpo) hyz)

/-- The position of the last element of a list without repetition is maximal (from
`List.Before.total` and `List.not_before_getLast`). -/
theorem List.idxOf_lt_of_getLast? {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a b : α} (ha : l.getLast? = some a) (hb : b ∈ l) (hba : b ≠ a) : l.idxOf b < l.idxOf a := by
  have hne : l ≠ [] := List.ne_nil_of_mem hb
  have hla : l.getLast hne = a := Option.some_injective _ ((List.getLast?_eq_getLast hne).symm.trans ha)
  rcases List.Before.total hb (hla ▸ List.getLast_mem hne) hba with h | h
  · exact h.2.2
  · rw [← hla] at h
    exact absurd h (List.not_before_getLast hnd hne b)

/-! ### The invariants -/

namespace Config

/-- An event inserted between the read and the write of a completed pair is causally before the
source of the read, which is inserted after the read. -/
def PairOrd (P : XProg Q) (c : Config Q) : Prop :=
  ∀ q m, P.RMW c.G q m → ∀ y ∈ c.G.events, c.pos q < c.pos y → c.pos y < c.pos m →
    ∃ w₀, c.G.mrf q = some (.w w₀) ∧ c.pos q < c.pos w₀ ∧ ReflTransGen c.G.porfStep y w₀

/-- At most one prospective pair; its read is the last inserted event, or reads from the last
inserted event, which every event inserted after the read precedes causally. -/
def PendOrd (P : XProg Q) (c : Config Q) : Prop :=
  ∀ r w, P.Mate c.G r w → (∀ r' w', P.Mate c.G r' w' → r' = r ∧ w' = w) ∧
    (c.order.getLast? = some r ∨ ∃ w₀, c.order.getLast? = some w₀ ∧ c.G.mrf r = some (.w w₀) ∧
      ∀ y ∈ c.G.events, c.pos r < c.pos y → ReflTransGen c.G.porfStep y w₀)

end Config

section Steps

variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q} {c c' H : Config Q} {e r : Ev Q}
  {next : Graph Q → Option (Ev Q)}

/-- The prospective pair is the next event, for every scheduler with the mate rule. -/
theorem next_of_mate (hσ : SchedE M P next) (hp : c.PendOrd P) {r w : Ev Q}
    (h : P.Mate c.G r w) : next c.G = some w := by
  obtain ⟨r', w', hr', hn⟩ := hσ.mate_first c.G ⟨r, w, h⟩
  rw [hn, ((hp r w h).1 r' w' hr').2]

/-- The prospective pair is the next event. -/
theorem nextE_of_mate (hp : c.PendOrd P) {r w : Ev Q} (h : P.Mate c.G r w) :
    M.nextE P c.G = some w :=
  next_of_mate (schedE_nextE M P) hp h

/-- `StepE` is a step of the search for the scheduler `nextE`. -/
theorem StepE.stepN (hs : StepE M tie P c c') : StepN M tie (M.nextE P) c c' := by
  cases hs with
  | nr h => exact .nr h
  | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
  | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
  | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5

/-- `addLike_add` for a next event of the program. -/
theorem addLike_add' (hc : c.InvE M P.toProgram) {t : Tid} (hn : P.nextEv c.G t = some e)
    (src : Option (Src Q)) (msrc : Option (MSrc Q)) (out : Option Val) :
    AddLike c (c.add e src msrc out) e := by
  have hidx := P.idx_of_nextEv hn
  refine ⟨hc.wf.not_mem_of_idx_eq_cnt hidx, hidx, rfl, rfl, fun y hy => ?_⟩
  simp only [Config.add, add_rf, add_mrf, add_nd, Function.update_of_ne hy, and_self]

/-- `addLike_addAt` for a next event of the program. -/
theorem addLike_addAt' (hc : c.InvE M P.toProgram) {t : Tid} (hn : P.nextEv c.G t = some e)
    (wp : MSrc Q) : AddLike c (c.addAt e wp) e := by
  have hidx := P.idx_of_nextEv hn
  refine ⟨hc.wf.not_mem_of_idx_eq_cnt hidx, hidx, rfl, rfl, fun y hy => ?_⟩
  simp only [Config.addAt, Graph.addAt, Function.update_of_ne hy, and_self]

/-! #### Add-like successors -/

namespace Config.AddLike

variable (hA : AddLike c c' e)
include hA

theorem traceBefore_eq (hw : c.G.Wf) {μ : Loc → Val} {t : Tid} {i : ℕ}
    (hi : t ≠ e.tid ∨ i ≤ e.idx) : c.G.traceBefore μ t i = c'.G.traceBefore μ t i := by
  refine traceBefore_congr_thread fun y hyt hyi => ⟨?_, fun hy => ?_⟩
  · rw [hA.events, Finset.mem_insert]
    refine ⟨Or.inr, fun h => h.resolve_left ?_⟩
    rintro rfl
    rcases hi with h | h
    · exact h hyt.symm
    · omega
  · have hye : y ≠ e := fun h => hA.nmem (h ▸ hy)
    obtain ⟨h1, h2, h3⟩ := hA.src y hye
    exact ⟨h1.symm, h2.symm, h3.symm⟩

theorem isEx_iff (P : XProg Q) (hw : c.G.Wf) {x : Ev Q} (hx : x ∈ c.G.events) :
    P.IsEx c'.G x ↔ P.IsEx c.G x := by
  refine (P.isEx_congr (hA.traceBefore_eq hw ?_)).symm
  by_cases ht : x.tid = e.tid
  · right
    have h1 := hw.idx_lt_cnt hx
    rw [ht, ← hA.idx] at h1
    exact h1.le
  · exact Or.inl ht

theorem pos_e (hc : c.Inv Model.wfM R) : c'.pos e = c.order.length := by
  have heo : e ∉ c.order := fun h => hA.nmem ((hc.mem e).mp h)
  simp only [pos, hA.order, List.idxOf_append_of_notMem heo, List.idxOf_cons_self, add_zero]

/-- A prospective pair of an add-like successor whose read is old is one of `c`, in another
thread. -/
theorem mate (hc : c.InvE M P.toProgram) (hc' : c'.G.Wf) {q w : Ev Q} (h : P.Mate c'.G q w)
    (hqe : q ≠ e) : P.Mate c.G q w ∧ q.tid ≠ e.tid := by
  obtain ⟨hq, hR, hX, hth, hn, hi, hW, hf⟩ := h
  have hqc : q ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hq
    exact hq.resolve_left hqe
  have hwt : w.tid = q.tid := nextEv_tid hn
  have htne : q.tid ≠ e.tid := by
    intro ht
    have h1 := hc'.idx_lt_cnt (show e ∈ c'.G.events by rw [hA.events]; exact Finset.mem_insert_self _ _)
    have h2 := P.idx_of_nextEv hn
    have h3 := hc.wf.idx_lt_cnt hqc
    rw [hwt, ht] at h2
    rw [ht, ← hA.idx] at h3
    omega
  have hev : ∀ x : Ev Q, x.tid = q.tid → (x ∈ c.G.events ↔ x ∈ c'.G.events) := fun x hxt => by
    rw [hA.events, Finset.mem_insert]
    refine ⟨Or.inr, fun h => h.resolve_left ?_⟩
    rintro rfl
    exact htne hxt.symm
  have hrn : ∀ x ∈ c.G.events, x.tid = q.tid →
      c.G.rf x = c'.G.rf x ∧ c.G.mrf x = c'.G.mrf x ∧ c.G.nd x = c'.G.nd x := fun x hx _ => by
    have hxe : x ≠ e := fun h => hA.nmem (h ▸ hx)
    obtain ⟨h1, h2, h3⟩ := hA.src x hxe
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  have hcnt : c'.G.cnt q.tid = c.G.cnt q.tid := by
    unfold Graph.cnt
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hev x h2).mpr h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(hev x h2).mp h1, h2⟩⟩
  have htr : c'.G.trace P.init q.tid = c.G.trace P.init q.tid := by
    unfold Graph.trace
    rw [hcnt]
    exact (traceBefore_congr_thread fun y hyt _ => ⟨hev y hyt, fun hy => hrn y hy hyt⟩).symm
  have hn' : P.nextEv c.G q.tid = some w := by
    rw [← nextEv_congr_thread (G := c.G) (G' := c'.G) hev hrn]
    exact hn
  refine ⟨⟨hqc, hR, (hA.isEx_iff P hc.wf hqc).mp hX, hth, hn', hi, hW, ?_⟩, htne⟩
  rw [hwt, ← htr, ← hwt]
  exact hf

/-- A completed pair of an add-like successor whose write is old is one of `c`. -/
theorem rmw_old (hw : c.G.Wf) {q m : Ev Q} (h : P.RMW c'.G q m) (hme : m ≠ e) :
    P.RMW c.G q m := by
  obtain ⟨hq, hm, ht, hi, hR, hW, hXq, hXm⟩ := h
  have hmc : m ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hm; exact hm.resolve_left hme
  have hqe : q ≠ e := by
    intro hqe
    rw [hqe] at ht hi
    have h1 := hw.idx_lt_cnt hmc
    rw [ht, ← hA.idx] at h1
    omega
  have hqc : q ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hq; exact hq.resolve_left hqe
  exact ⟨hqc, hmc, ht, hi, hR, hW, (hA.isEx_iff P hw hqc).mp hXq, (hA.isEx_iff P hw hmc).mp hXm⟩

/-- A completed pair of an add-like successor is one of `c`, or its write is the added event and
it was prospective in `c`. -/
theorem rmw (hc : c.InvE M P.toProgram) (hn : P.nextEv c.G e.tid = some e) {q m : Ev Q}
    (h : P.RMW c'.G q m) : (m = e ∧ P.Mate c.G q e) ∨ P.RMW c.G q m := by
  by_cases hme : m = e
  · subst hme
    obtain ⟨hq, -, ht, hi, hR, hW, hXq, hXm⟩ := h
    have hqe : q ≠ m := fun h' => by rw [h'] at hi; omega
    have hqc : q ∈ c.G.events := by
      rw [hA.events, Finset.mem_insert] at hq; exact hq.resolve_left hqe
    left
    refine ⟨rfl, hqc, hR, (hA.isEx_iff P hc.wf hqc).mp hXq,
      ht ▸ tid_mem_of_nextEv hc.wf hc.exec hn, ht ▸ hn, hi, hW, ?_⟩
    have h1 : c.G.trace P.init m.tid = c'.G.traceBefore P.init m.tid m.idx := by
      unfold Graph.trace
      rw [← hA.idx]
      exact hA.traceBefore_eq hc.wf (Or.inr le_rfl)
    rw [h1]
    exact hXm
  · exact Or.inr (hA.rmw_old hc.wf h hme)

end Config.AddLike

/-! #### Revisit successors -/

namespace Config.RevShape

variable (hR : RevShape H r e c') (hH : H.Inv Model.wfM P.toProgram) (hg : RevGuard tie H r e)
include hR hH hg

/-- No kept event is a later event of the thread of the revisited event. -/
theorem not_po_r {x : Ev Q} (hx : x ∈ c'.G.events) (hrx : H.G.po r x) : False := by
  obtain ⟨hxH, hxd⟩ := (hR.mem x).mp hx
  by_cases hxe : x = e
  · subst hxe
    exact hg.nporf (TransGen.single (Or.inl hrx))
  · have hpos := hH.pos_lt hrx
    have : H.G.porf x e := by
      by_contra hn
      exact hxd (mem_del.mpr ⟨hxH, hxe, hpos, hn⟩)
    exact hg.nporf (TransGen.head (Or.inl hrx) this)

/-- The earlier events of the thread of a kept event are kept and are not the revisited event. -/
theorem pred_kept {x y : Ev Q} (hx : x ∈ c'.G.events) (hy : y ∈ H.G.events) (hyt : y.tid = x.tid)
    (hyi : y.idx < x.idx) : y ∈ c'.G.events ∧ y ≠ r := by
  obtain ⟨hxH, hxd⟩ := (hR.mem x).mp hx
  have hpo : H.G.po y x := ⟨hy, hxH, hyt, hyi⟩
  refine ⟨(hR.mem y).mpr ⟨hy, del_po hH hpo hxd⟩, ?_⟩
  rintro rfl
  exact hR.not_po_r hH hg hx hpo

theorem traceBefore_eq {μ : Loc → Val} {t : Tid} {i : ℕ}
    (h : ∀ y ∈ H.G.events, y.tid = t → y.idx < i → y ∈ c'.G.events ∧ y ≠ r) :
    H.G.traceBefore μ t i = c'.G.traceBefore μ t i := by
  refine traceBefore_congr_thread fun y hyt hyi => ⟨⟨fun hy => (h y hy hyt hyi).1,
    fun hy => ((hR.mem y).mp hy).1⟩, fun hy => ?_⟩
  obtain ⟨hy', hyr⟩ := h y hy hyt hyi
  obtain ⟨h1, h2⟩ := hR.src y hy' hyr
  exact ⟨h1.symm, h2.symm, (hR.nd y hy').symm⟩

theorem isEx_iff {x : Ev Q} (hx : x ∈ c'.G.events) : P.IsEx c'.G x ↔ P.IsEx H.G x :=
  (P.isEx_congr (hR.traceBefore_eq hH hg fun y hy hyt hyi =>
    hR.pred_kept hH hg hx hy hyt hyi)).symm

theorem rmw {q m : Ev Q} (h : P.RMW c'.G q m) : P.RMW H.G q m := by
  obtain ⟨hq, hm, ht, hi, hRd, hW, hXq, hXm⟩ := h
  exact ⟨((hR.mem q).mp hq).1, ((hR.mem m).mp hm).1, ht, hi, hRd, hW,
    (hR.isEx_iff hH hg hq).mp hXq, (hR.isEx_iff hH hg hm).mp hXm⟩

/-- A prospective pair of a revisit successor whose read is not the revisited event was
prospective in `H`, or its read had a completed pair in `H` whose write is deleted. -/
theorem mate {q w : Ev Q} (h : P.Mate c'.G q w) (hqr : q ≠ r) (hc' : c'.G.Wf) :
    P.Mate H.G q w ∨ ∃ m ∈ H.del r e, P.RMW H.G q m := by
  obtain ⟨hq, hRd, hX, hth, hn, hi, hW, hf⟩ := h
  have hqH := ((hR.mem q).mp hq).1
  have hwt : w.tid = q.tid := nextEv_tid hn
  have hcnt' : c'.G.cnt q.tid = q.idx + 1 := by
    have := P.idx_of_nextEv hn
    rw [hwt] at this
    omega
  have hbelow : ∀ y ∈ H.G.events, y.tid = q.tid → y.idx < q.idx + 1 →
      y ∈ c'.G.events ∧ y ≠ r := fun y hy hyt hyi => by
    rcases Nat.lt_or_ge y.idx q.idx with hlt | hge
    · exact hR.pred_kept hH hg hq hy hyt hlt
    · have : y = q := hH.wf.idx_inj y hy q hqH hyt (by omega)
      subst this
      exact ⟨hq, hqr⟩
  have htr : c'.G.trace P.init q.tid = H.G.traceBefore P.init q.tid (q.idx + 1) := by
    unfold Graph.trace
    rw [hcnt']
    exact (hR.traceBefore_eq hH hg hbelow).symm
  have hXq : P.IsEx H.G q := (hR.isEx_iff hH hg hq).mp hX
  by_cases hex : ∃ m ∈ H.G.events, m.tid = q.tid ∧ m.idx = q.idx + 1
  · obtain ⟨m, hm, hmt, hmi⟩ := hex
    have hmk : m ∉ c'.G.events := fun hm' => by
      have := hc'.idx_lt_cnt hm'
      rw [hmt, hcnt'] at this
      omega
    have hmd : m ∈ H.del r e := by
      by_contra hn'
      exact hmk ((hR.mem m).mpr ⟨hm, hn'⟩)
    have hnm : P.nextEv c'.G m.tid = some m := by
      refine nextEv_eq_of_exec hH.exec hm (by rw [hmt, hcnt', hmi]) ?_
      rw [hmt, hmi]
      exact (hR.traceBefore_eq hH hg hbelow).symm
    have hwm : w = m := by
      rw [hmt, hn] at hnm
      exact Option.some.inj hnm
    subst hwm
    refine Or.inr ⟨w, hmd, hqH, hm, hmt, hmi, hRd, hW, hXq, ?_⟩
    unfold XProg.IsEx
    rw [hmt, hmi, ← htr]
    rw [hwt] at hf
    exact hf
  · push Not at hex
    have hcntH : H.G.cnt q.tid = q.idx + 1 := by
      have h1 := hH.wf.idx_lt_cnt hqH
      by_contra hne
      obtain ⟨m, hm, hmt, hmi⟩ := (hH.wf.exists_idx_iff q.tid (q.idx + 1)).mpr (by omega)
      exact hex m hm hmt hmi
    have hnH : P.nextEv H.G q.tid = some w := by
      unfold Program.nextEv
      have : H.G.trace P.init q.tid = c'.G.trace P.init q.tid := by
        unfold Graph.trace
        rw [hcntH]
        exact htr.symm
      rw [this, hcntH, ← hcnt']
      exact hn
    refine Or.inl ⟨hqH, hRd, hXq, hth, hnH, hi, hW, ?_⟩
    have : H.G.trace P.init w.tid = c'.G.trace P.init w.tid := by
      rw [hwt]
      unfold Graph.trace
      rw [hcntH, hcnt']
      exact (hR.traceBefore_eq hH hg hbelow)
    rw [this]
    exact hf

end Config.RevShape

/-! #### Mate protection -/

/-- **Mate protection.** In a configuration with `PairOrd`, a guarded revisit of `r` by the next
event `e` deletes the write of a completed pair only together with its read, or the read is
`r`: otherwise `r` lies between the read and the write in the insertion order, so it is causally
before the source of the read, which is read backward; then `r` is protected, which a guarded
revisit excludes (`not_prot_r`). -/
theorem mate_protect_core (hc : c.InvE M P.toProgram) (hpo : c.PairOrd P)
    (hn : P.nextEv c.G e.tid = some e) (hg : RevGuard tie (c.add e none none none) r e)
    {q m : Ev Q} (hpair : P.RMW c.G q m) (hm : m ∈ (c.add e none none none).del r e) :
    q = r ∨ q ∈ (c.add e none none none).del r e := by
  set H := c.add e none none none with hHdef
  by_contra hcon
  push Not at hcon
  obtain ⟨hqr, hqd⟩ := hcon
  have hHi : H.Inv Model.wfM P.toProgram := invS_iff.mp (guard_invS hc hn hg.kinds.2.1).1
  have hA : AddLike c H e := addLike_add' hc hn none none none
  obtain ⟨-, hread, -⟩ := add_facts hc.inv hn
  obtain ⟨hqc, hmc, hmt, hmi, hRd, -, -, -⟩ := id hpair
  obtain ⟨hmH, hme, hrm, hmn⟩ := mem_del.mp hm
  have hqH : q ∈ H.G.events := by rw [hA.events]; exact Finset.mem_insert_of_mem hqc
  have hqe : q ≠ e := fun h => hA.nmem (h ▸ hqc)
  have hqn : ¬ H.G.porf q e := fun h => by
    rcases hHi.wf.porf_of_read hRd hmH hmt hmi h with h' | h'
    · exact hme h'.symm
    · exact hmn h'
  have hqr' : ¬ H.pos r < H.pos q := fun h => hqd (mem_del.mpr ⟨hqH, hqe, h, hqn⟩)
  have hrH : r ∈ H.G.events := hg.mem
  have hre : r ≠ e := hg.kinds.2.2
  have hrc : r ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hrH; exact hrH.resolve_left hre
  have hqpos : H.pos q < H.pos r := by
    rcases Nat.lt_trichotomy (H.pos q) (H.pos r) with h | h | h
    · exact h
    · exact absurd ((pos_inj ((hHi.mem q).mpr hqH)).mp h) hqr
    · exact absurd h hqr'
  rw [hA.pos_old hc.inv hqc, hA.pos_old hc.inv hrc] at hqpos
  rw [hA.pos_old hc.inv hrc, hA.pos_old hc.inv hmc] at hrm
  obtain ⟨w₀, hw₀, hqw, hpath⟩ := hpo q m hpair r hrc hqpos hrm
  have hw₀c : w₀ ∈ c.G.events := (hc.wf.mrf_mem _ _ hw₀).1
  have hbw : H.BwRead q w₀ := by
    refine ⟨Or.inr ⟨hqH, ?_⟩, ?_⟩
    · exact ((hA.src q hqe).2.1).trans hw₀
    · rw [hA.pos_old hc.inv hqc, hA.pos_old hc.inv hw₀c]
      exact hqw
  exact not_prot_r hHi hg hread ⟨w₀, q, Must.rtg_lift (fun _ => True) hpath (fun _ _ => trivial)
    (fun _ _ h _ _ => hA.porfStep hc.inv h), hbw⟩

/-! #### Helpers -/

theorem XProg.Mate.write_eq {G : Graph Q} {q w w' : Ev Q} (h : P.Mate G q w) (h' : P.Mate G q w') :
    w = w' := by
  have h1 := h.2.2.2.2.1
  rw [h'.2.2.2.2.1] at h1
  exact (Option.some.inj h1).symm

/-- If some pair is prospective, the event chosen by a scheduler with the mate rule is a
write. -/
theorem isWrite_of_next_of_mate (hσ : SchedE M P next) (hn : next c.G = some e) {q w : Ev Q}
    (h : P.Mate c.G q w) : e.IsWrite := by
  obtain ⟨r', w', hr', hn'⟩ := hσ.mate_first c.G ⟨q, w, h⟩
  rw [hn] at hn'
  cases hn'
  exact hr'.2.2.2.2.2.2.1

/-- If some pair is prospective, the event chosen by `nextE` is a write. -/
theorem isWrite_of_nextE_of_mate (hn : M.nextE P c.G = some e) {q w : Ev Q} (h : P.Mate c.G q w) :
    e.IsWrite :=
  isWrite_of_next_of_mate (schedE_nextE M P) hn h

/-- The event of a non-revisit step without `co` position is not a write. -/
theorem NrAddE.not_isWrite {G : Graph Q} {src msrc out} (h : NrAddE M P G e src msrc out) :
    ¬ e.IsWrite := by
  intro hW
  rcases h.2 with ⟨v, hN, -⟩ | ⟨hR, -⟩ | ⟨x, hR, -⟩ | ⟨hS, -⟩ | ⟨hL, -⟩
  · exact hW.not_isND hN
  · exact hW.not_isRecv hR
  · exact hW.not_isRead hR.isRead
  · exact hW.not_isSend hS
  · exact hW.not_isLoc hL

theorem Config.pos_lt_of_getLast? (hc : c.InvE M P.toProgram) {a b : Ev Q}
    (ha : c.order.getLast? = some a) (hb : b ∈ c.G.events) (hba : b ≠ a) : c.pos b < c.pos a :=
  List.idxOf_lt_of_getLast? hc.nodup ha ((hc.mem b).mpr hb) hba

/-- The source of the read of a prospective pair, for an event inserted after the read. -/
theorem Config.PendOrd.src (hc : c.InvE M P.toProgram) (hpe : c.PendOrd P) {q w : Ev Q}
    (hm : P.Mate c.G q w) {y : Ev Q} (hy : y ∈ c.G.events) (hlt : c.pos q < c.pos y) :
    ∃ w₀ ∈ c.G.events, c.G.mrf q = some (.w w₀) ∧ c.pos q < c.pos w₀ ∧
      ReflTransGen c.G.porfStep y w₀ := by
  have hyq : y ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  rcases (hpe q w hm).2 with hl | ⟨w₀, hl, hmrf, hall⟩
  · exact absurd hlt (not_lt.mpr (Config.pos_lt_of_getLast? hc hl hy hyq).le)
  · obtain ⟨hw₀, x, -, hx⟩ := hc.wf.mrf_mem _ _ hmrf
    have hqw : q ≠ w₀ := fun h => hm.2.1.not_isWrite (h ▸ hx.isWrite)
    exact ⟨w₀, hw₀, hmrf, Config.pos_lt_of_getLast? hc hl hm.1 hqw, hall y hy hlt⟩

/-- Facts of `c` about a read, its source and a path survive an add-like step. -/
theorem Config.AddLike.lift (hA : AddLike c c' e) (hc : c.Inv Model.wfM R) {q y w₀ : Ev Q}
    (hq : q ∈ c.G.events) (hw : w₀ ∈ c.G.events) (hmrf : c.G.mrf q = some (.w w₀))
    (hlt : c.pos q < c.pos w₀) (hp : ReflTransGen c.G.porfStep y w₀) :
    c'.G.mrf q = some (.w w₀) ∧ c'.pos q < c'.pos w₀ ∧ ReflTransGen c'.G.porfStep y w₀ := by
  have hqe : q ≠ e := fun h => hA.nmem (h ▸ hq)
  refine ⟨(hA.src q hqe).2.1.trans hmrf, ?_, Must.rtg_lift (fun _ => True) hp
    (fun _ _ => trivial) (fun _ _ h _ _ => hA.porfStep hc h)⟩
  rw [hA.pos_old hc hq, hA.pos_old hc hw]
  exact hlt

/-- The pair condition for a completed pair of `c` after an add-like step. -/
theorem Config.AddLike.pairOrd_old (hA : AddLike c c' e) (hc : c.InvE M P.toProgram)
    (hpo : c.PairOrd P) {q m : Ev Q} (hqm : P.RMW c.G q m) {y : Ev Q} (hy : y ∈ c'.G.events)
    (h1 : c'.pos q < c'.pos y) (h2 : c'.pos y < c'.pos m) :
    ∃ w₀, c'.G.mrf q = some (.w w₀) ∧ c'.pos q < c'.pos w₀ ∧ ReflTransGen c'.G.porfStep y w₀ := by
  have hq := hqm.1
  have hm := hqm.2.1
  have hye : y ≠ e := by
    rintro rfl
    rw [hA.pos_e hc.inv, hA.pos_old hc.inv hm] at h2
    exact absurd (List.idxOf_lt_length_of_mem ((hc.mem m).mpr hm)) (not_lt.mpr h2.le)
  have hyc : y ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hy; exact hy.resolve_left hye
  rw [hA.pos_old hc.inv hq, hA.pos_old hc.inv hyc] at h1
  rw [hA.pos_old hc.inv hyc, hA.pos_old hc.inv hm] at h2
  obtain ⟨w₀, hmrf, hlt, hp⟩ := hpo q m hqm y hyc h1 h2
  exact ⟨w₀, hA.lift hc.inv hq (hc.wf.mrf_mem _ _ hmrf).1 hmrf hlt hp⟩

/-- Facts of the guard graph about a read whose source is read backward survive the revisit. -/
theorem Config.RevShape.transport (hR : RevShape H r e c') (hH : H.Inv Model.wfM R)
    (hg : RevGuard tie H r e)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) {q y w₀ : Ev Q}
    (hq : q ∈ c'.G.events) (hqr : q ≠ r) (hqe : q ≠ e) (hwe : w₀ ≠ e)
    (hmrf : H.G.mrf q = some (.w w₀)) (hlt : H.pos q < H.pos w₀)
    (hp : ReflTransGen H.G.porfStep y w₀) :
    c'.G.mrf q = some (.w w₀) ∧ c'.pos q < c'.pos w₀ ∧ ReflTransGen c'.G.porfStep y w₀ := by
  obtain ⟨hqH, hqd⟩ := (hR.mem q).mp hq
  have hbw : H.BwRead q w₀ := ⟨Or.inr ⟨hqH, hmrf⟩, hlt⟩
  have hkeep : ∀ z, H.Prot z → z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r := fun z hz =>
    ⟨hz.mem hH, prot_not_del hH hg hread hz, fun h => not_prot_r hH hg hread (h ▸ hz)⟩
  have hw := hkeep w₀ ⟨w₀, q, .refl, hbw⟩
  refine ⟨(hR.src q hq hqr).2.trans hmrf, ?_, ?_⟩
  · exact (hR.pos_lt_iff hH hqH hw.1 hqd hw.2.1 hqe hwe).mpr hlt
  · exact Must.rtg_lift (fun z => z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r) hp
      (fun z hz => hkeep z ⟨w₀, q, hz, hbw⟩)
      fun u v huv hu hv => hR.porfStep huv hu.1 hv.1 hu.2.1 hv.2.1 hv.2.2

/-! #### Preservation -/

/-- A prospective pair after a guarded revisit has the revisited event as its read, for every
scheduler with the mate rule. -/
theorem revisit_mate_eqN (hσ : SchedE M P next) (hc : c.InvE M P.toProgram) (hpo : c.PairOrd P) (hpe : c.PendOrd P)
    (hnE : next c.G = some e) (hn : P.nextEv c.G e.tid = some e)
    (hg : RevGuard tie (c.add e none none none) r e)
    (hR : RevShape (c.add e none none none) r e c') (hc' : c'.G.Wf) {q w : Ev Q}
    (h : P.Mate c'.G q w) : q = r := by
  set H := c.add e none none none with hHdef
  by_contra hqr
  have hHi : H.Inv Model.wfM P.toProgram := invS_iff.mp (guard_invS hc hn hg.kinds.2.1).1
  have hA : AddLike c H e := addLike_add' hc hn none none none
  rcases hR.mate hHi hg h hqr hc' with hm | ⟨m, hmd, hqm⟩
  · have hqe : q ≠ e := fun h' => by
      rcases hg.kinds.2.1 with hS | hW
      · exact hm.2.1.not_isSend (h' ▸ hS)
      · exact hm.2.1.not_isWrite (h' ▸ hW)
    obtain ⟨hmc, htne⟩ := hA.mate hc hHi.wf hm hqe
    have hw := next_of_mate hσ hpe hmc
    rw [hnE] at hw
    cases hw
    exact htne (nextEv_tid hmc.2.2.2.2.1).symm
  · rcases hA.rmw hc hn hqm with ⟨rfl, -⟩ | hqm'
    · exact (mem_del.mp hmd).2.1 rfl
    · rcases mate_protect_core hc hpo hn hg hqm' hmd with h' | h'
      · exact hqr h'
      · exact ((hR.mem q).mp h.1).2 h'

/-- A prospective pair after a guarded revisit has the revisited event as its read. -/
theorem revisit_mate_eq (hc : c.InvE M P.toProgram) (hpo : c.PairOrd P) (hpe : c.PendOrd P)
    (hnE : M.nextE P c.G = some e) (hn : P.nextEv c.G e.tid = some e)
    (hg : RevGuard tie (c.add e none none none) r e)
    (hR : RevShape (c.add e none none none) r e c') (hc' : c'.G.Wf) {q w : Ev Q}
    (h : P.Mate c'.G q w) : q = r :=
  revisit_mate_eqN (schedE_nextE M P) hc hpo hpe hnE hn hg hR hc' h

/-- Both invariants are preserved by every step of the search for a scheduler with the mate
rule. -/
theorem StepN.pairOrd_pendOrd (hσ : SchedE M P next) (hs : StepN M tie next c c') (hc : c.InvE M P.toProgram)
    (hpo : c.PairOrd P) (hpe : c.PendOrd P) : c'.PairOrd P ∧ c'.PendOrd P := by
  have hc' := StepN.invE hσ.schedSel hs hc
  cases hs with
  | @nr e src msrc out hadd =>
    have hnw : ¬ e.IsWrite := by
      intro hW
      rcases hadd.2 with ⟨v, hN, -⟩ | ⟨hR, -⟩ | ⟨x, hR, -⟩ | ⟨hS, -⟩ | ⟨hL, -⟩
      · exact hW.not_isND hN
      · exact hW.not_isRecv hR
      · exact hW.not_isRead hR.isRead
      · exact hW.not_isSend hS
      · exact hW.not_isLoc hL
    have hnoc : ∀ q w, ¬ P.Mate c.G q w := fun q w h => hnw (isWrite_of_next_of_mate hσ hadd.1 h)
    obtain ⟨hn, -⟩ := hσ.schedSel.nextEv_of_next hadd.1
    have hA : AddLike c (c.add e src msrc out) e := addLike_add' hc hn src msrc out
    have hold : ∀ q w, P.Mate (c.add e src msrc out).G q w → q = e := fun q w h => by
      by_contra hqe
      exact hnoc q w (hA.mate hc hc'.wf h hqe).1
    refine ⟨fun q m hqm y hy h1 h2 => ?_, fun q w h => ⟨fun q' w' h' => ?_, ?_⟩⟩
    · rcases hA.rmw hc hn hqm with ⟨-, hm⟩ | hqm'
      · exact absurd hm (hnoc q e)
      · exact hA.pairOrd_old hc hpo hqm' hy h1 h2
    · have h1 := hold q' w' h'
      have h2 := hold q w h
      rw [show q' = q from h1.trans h2.symm] at h'
      exact ⟨h1.trans h2.symm, h'.write_eq h⟩
    · left
      rw [hold q w h, hA.order]
      simp
  | @nrW e x wp hnE hW _ _ =>
    obtain ⟨hn, -⟩ := hσ.schedSel.nextEv_of_next hnE
    have hA : AddLike c (c.addAt e wp) e := addLike_addAt' hc hn wp
    refine ⟨fun q m hqm y hy h1 h2 => ?_, fun q w h => ?_⟩
    · rcases hA.rmw hc hn hqm with ⟨hme, hm⟩ | hqm'
      · rw [hme] at h2
        have hye : y ≠ e := fun h => by rw [h] at h2; exact lt_irrefl _ h2
        have hyc : y ∈ c.G.events := by
          rw [hA.events, Finset.mem_insert] at hy; exact hy.resolve_left hye
        rw [hA.pos_old hc.inv hm.1, hA.pos_old hc.inv hyc] at h1
        obtain ⟨w₀, hw₀, hmrf, hlt, hp⟩ := hpe.src hc hm hyc h1
        exact ⟨w₀, hA.lift hc.inv hm.1 hw₀ hmrf hlt hp⟩
      · exact hA.pairOrd_old hc hpo hqm' hy h1 h2
    · exfalso
      have hqe : q ≠ e := fun h' => h.2.1.not_isWrite (h' ▸ hW.isWrite)
      obtain ⟨hmc, htne⟩ := hA.mate hc hc'.wf h hqe
      have hw := next_of_mate hσ hpe hmc
      rw [hnE] at hw
      cases hw
      exact htne (nextEv_tid hmc.2.2.2.2.1).symm
  | @revS e r hnE hS hg _ =>
    obtain ⟨hn, -⟩ := hσ.schedSel.nextEv_of_next hnE
    set H := c.add e none none none with hHdef
    have hHi : H.Inv Model.wfM P.toProgram := invS_iff.mp (guard_invS hc hn (Or.inl hS)).1
    have hA : AddLike c H e := addLike_add' hc hn none none none
    obtain ⟨heH, hread, -⟩ := add_facts hc.inv hn
    have hR := revShapeS hHi hg hS
    have hrR : r.IsRecv := by
      rcases hg.target with ⟨h, -⟩ | ⟨x, -, hw⟩
      · exact h
      · exact absurd hS hw.isWrite.not_isSend
    have hnoc : ∀ q w, ¬ P.Mate c.G q w := fun q w h =>
      (isWrite_of_next_of_mate hσ hnE h).not_isSend hS
    refine ⟨fun q m hqm y hy h1 h2 => ?_, fun q w h => ?_⟩
    · have hqmH := hR.rmw hHi hg hqm
      rcases hA.rmw hc hn hqmH with ⟨-, hm⟩ | hqm'
      · exact absurd hm (hnoc q e)
      · have hqc := hqm'.1
        have hmc := hqm'.2.1
        have hqe : q ≠ e := fun h => hA.nmem (h ▸ hqc)
        have hme : m ≠ e := fun h => hA.nmem (h ▸ hmc)
        have hqr : q ≠ r := fun h => hqm'.2.2.2.2.1.not_isRecv (h ▸ hrR)
        obtain ⟨hyH, hyd⟩ := (hR.mem y).mp hy
        obtain ⟨hqH, hqd⟩ := (hR.mem q).mp hqm.1
        obtain ⟨hmH, hmd⟩ := (hR.mem m).mp hqm.2.1
        have hye : y ≠ e := by
          rintro rfl
          exact absurd (hR.pos_lt_e hHi hmH hmd hme) (not_lt.mpr h2.le)
        rw [hR.pos_lt_iff hHi hqH hyH hqd hyd hqe hye] at h1
        rw [hR.pos_lt_iff hHi hyH hmH hyd hmd hye hme] at h2
        have hyc : y ∈ c.G.events := by
          rw [hA.events, Finset.mem_insert] at hyH; exact hyH.resolve_left hye
        rw [hA.pos_old hc.inv hqc, hA.pos_old hc.inv hyc] at h1
        rw [hA.pos_old hc.inv hyc, hA.pos_old hc.inv hmc] at h2
        obtain ⟨w₀, hmrf, hlt, hp⟩ := hpo q m hqm' y hyc h1 h2
        have hw₀ := (hc.wf.mrf_mem _ _ hmrf).1
        obtain ⟨hmrf', hlt', hp'⟩ := hA.lift hc.inv hqc hw₀ hmrf hlt hp
        exact ⟨w₀, hR.transport hHi hg hread hqm.1 hqr hqe (fun h => hA.nmem (h ▸ hw₀))
          hmrf' hlt' hp'⟩
    · exfalso
      have hqr := revisit_mate_eqN hσ hc hpo hpe hnE hn hg hR hc'.wf h
      exact h.2.1.not_isRecv (hqr ▸ hrR)
  | @revW e r x wp hnE hW hg _ _ =>
    obtain ⟨hn, -⟩ := hσ.schedSel.nextEv_of_next hnE
    set H := c.add e none none none with hHdef
    have hHi : H.Inv Model.wfM P.toProgram :=
      invS_iff.mp (guard_invS hc hn (Or.inr hW.isWrite)).1
    have hA : AddLike c H e := addLike_add' hc hn none none none
    obtain ⟨heH, hread, -⟩ := add_facts hc.inv hn
    have hR := revShapeW hHi hg hW heH wp
    have hre : r ≠ e := hg.kinds.2.2
    have hrH : r ∈ H.G.events := hg.mem
    refine ⟨fun q m hqm y hy h1 h2 => ?_, fun q w h => ?_⟩
    · have hqmH := hR.rmw hHi hg hqm
      obtain ⟨hyH, hyd⟩ := (hR.mem y).mp hy
      obtain ⟨hqH, hqd⟩ := (hR.mem q).mp hqm.1
      obtain ⟨hmH, hmd⟩ := (hR.mem m).mp hqm.2.1
      have hqr : q ≠ r := by
        rintro rfl
        exact hR.not_po_r hHi hg hqm.2.1 ⟨hrH, hmH, hqmH.2.2.1.symm, by rw [hqmH.2.2.2.1]; omega⟩
      have hqc : q ∈ c.G.events := by
        rw [hA.events, Finset.mem_insert] at hqH
        refine hqH.resolve_left fun h => ?_
        exact hqmH.2.2.2.2.1.not_isWrite (h ▸ hW.isWrite)
      have hqe : q ≠ e := fun h => hA.nmem (h ▸ hqc)
      have hye : y ≠ e := by
        intro hye
        rw [hye] at h2
        by_cases hme : m = e
        · rw [hme] at h2; exact lt_irrefl _ h2
        · exact absurd (hR.pos_lt_e hHi hmH hmd hme) (not_lt.mpr h2.le)
      rw [hR.pos_lt_iff hHi hqH hyH hqd hyd hqe hye] at h1
      have hyc : y ∈ c.G.events := by
        rw [hA.events, Finset.mem_insert] at hyH; exact hyH.resolve_left hye
      rw [hA.pos_old hc.inv hqc, hA.pos_old hc.inv hyc] at h1
      have hfin : ∀ w₀ ∈ c.G.events, c.G.mrf q = some (.w w₀) → c.pos q < c.pos w₀ →
          ReflTransGen c.G.porfStep y w₀ → ∃ w₀, (H.revisitCfgW r e wp).G.mrf q = some (.w w₀) ∧
            (H.revisitCfgW r e wp).pos q < (H.revisitCfgW r e wp).pos w₀ ∧
            ReflTransGen (H.revisitCfgW r e wp).G.porfStep y w₀ := by
        intro w₀ hw₀ hmrf hlt hp
        obtain ⟨hmrf', hlt', hp'⟩ := hA.lift hc.inv hqc hw₀ hmrf hlt hp
        exact ⟨w₀, hR.transport hHi hg hread hqm.1 hqr hqe (fun h => hA.nmem (h ▸ hw₀))
          hmrf' hlt' hp'⟩
      rcases hA.rmw hc hn hqmH with ⟨-, hm⟩ | hqm'
      · obtain ⟨w₀, hw₀, hmrf, hlt, hp⟩ := hpe.src hc hm hyc h1
        exact hfin w₀ hw₀ hmrf hlt hp
      · have hmc := hqm'.2.1
        have hme : m ≠ e := fun h => hA.nmem (h ▸ hmc)
        rw [← hA.pos_old hc.inv hyc, ← hA.pos_old hc.inv hqc] at h1
        rw [hR.pos_lt_iff hHi hyH hmH hyd hmd hye hme, hA.pos_old hc.inv hyc,
          hA.pos_old hc.inv hmc] at h2
        rw [hA.pos_old hc.inv hqc, hA.pos_old hc.inv hyc] at h1
        obtain ⟨w₀, hmrf, hlt, hp⟩ := hpo q m hqm' y hyc h1 h2
        exact hfin w₀ (hc.wf.mrf_mem _ _ hmrf).1 hmrf hlt hp
    · have hqr := revisit_mate_eqN hσ hc hpo hpe hnE hn hg hR hc'.wf h
      subst hqr
      refine ⟨fun q' w' h' => ?_, Or.inr ⟨e, ?_, ?_, fun y hy hlt => ?_⟩⟩
      · have := revisit_mate_eqN hσ hc hpo hpe hnE hn hg hR hc'.wf h'
        subst this
        exact ⟨rfl, h'.write_eq h⟩
      · rw [hR.order]
        simp
      · rcases hR.rd with h' | h'
        · exact absurd (hc'.wf.rf_match _ _ h'.2).isSend hW.isWrite.not_isSend
        · exact h'.2
      · by_cases hye : y = e
        · rw [hye]
        · obtain ⟨hyH, hyd⟩ := (hR.mem y).mp hy
          obtain ⟨hqH, hqd⟩ := (hR.mem q).mp h.1
          rw [hR.pos_lt_iff hHi hqH hyH hqd hyd hre hye] at hlt
          have hporf : H.G.porf y e := by
            by_contra hn'
            exact hyd (mem_del.mpr ⟨hyH, hye, hlt, hn'⟩)
          exact (porf_revisit_to_e hHi hg hR heH hporf).to_reflTransGen

/-- Both invariants are preserved by every step. -/
theorem StepE.pairOrd_pendOrd (hs : StepE M tie P c c') (hc : c.InvE M P.toProgram)
    (hpo : c.PairOrd P) (hpe : c.PendOrd P) : c'.PairOrd P ∧ c'.PendOrd P :=
  StepN.pairOrd_pendOrd (schedE_nextE M P) hs.stepN hc hpo hpe

/-- Both invariants hold on every reached configuration. -/
theorem ReachE.pairOrd_pendOrd (h : ReachE M tie P c) : c.PairOrd P ∧ c.PendOrd P := by
  induction h with
  | refl =>
    refine ⟨fun q m hqm => ?_, fun q w h => ?_⟩
    · exact absurd hqm.1 (by simp [Config.init, Graph.empty])
    · exact absurd h.1 (by simp [Config.init, Graph.empty])
  | tail hr hs ih => exact hs.pairOrd_pendOrd (ReachE.sound hr) ih.1 ih.2

/-- The invariant and both pair invariants hold on every configuration reached by the search for
a scheduler with the mate rule. -/
theorem ReachN.invE_pairOrd_pendOrd (hσ : SchedE M P next) (h : ReachN M tie next c) :
    c.InvE M P.toProgram ∧ c.PairOrd P ∧ c.PendOrd P := by
  induction h with
  | refl =>
    refine ⟨Config.inv_init, fun q m hqm => ?_, fun q w h => ?_⟩
    · exact absurd hqm.1 (by simp [Config.init, Graph.empty])
    · exact absurd h.1 (by simp [Config.init, Graph.empty])
  | tail _ hs ih =>
    exact ⟨StepN.invE hσ.schedSel hs ih.1, hs.pairOrd_pendOrd hσ ih.1 ih.2.1 ih.2.2⟩

/-- Both invariants hold on every configuration reached by the search for a scheduler with the
mate rule. -/
theorem ReachN.pairOrd_pendOrd (hσ : SchedE M P next) (h : ReachN M tie next c) :
    c.PairOrd P ∧ c.PendOrd P :=
  (h.invE_pairOrd_pendOrd hσ).2

/-! ### Corollaries -/

/-- **(P7') under deferral**: a reached configuration has at most one prospective pair; its
write is the next event; its read is the last inserted event or reads from it. -/
theorem pendingE (h : ReachE M tie P c) {r w : Ev Q} (hm : P.Mate c.G r w) :
    (∀ r' w', P.Mate c.G r' w' → r' = r ∧ w' = w) ∧ M.nextE P c.G = some w ∧
      (c.order.getLast? = some r ∨ ∃ w₀, c.order.getLast? = some w₀ ∧ c.G.mrf r = some (.w w₀)) := by
  have hpe := h.pairOrd_pendOrd.2
  refine ⟨(hpe r w hm).1, nextE_of_mate hpe hm, ?_⟩
  rcases (hpe r w hm).2 with hl | ⟨w₀, hl, hmrf, -⟩
  · exact Or.inl hl
  · exact Or.inr ⟨w₀, hl, hmrf⟩

/-- **Ordering around a pair**: every event inserted between the read and the write of a
completed pair is causally before the write. -/
theorem pair_order_between (h : ReachE M tie P c) {q m : Ev Q} (hpair : P.RMW c.G q m) {y : Ev Q}
    (hq : c.order.Before q y) (hy : c.order.Before y m) : c.G.porf y m := by
  have hc := h.sound
  obtain ⟨w₀, hmrf, -, hp⟩ := h.pairOrd_pendOrd.1 q m hpair y ((hc.mem y).mp hq.2.1) hq.2.2 hy.2.2
  have hw₀q : c.G.porf w₀ q := TransGen.single (Or.inr (Or.inr ⟨hpair.1, hmrf⟩))
  have hqm : c.G.porf q m :=
    TransGen.single (Or.inl ⟨hpair.1, hpair.2.1, hpair.2.2.1.symm, by rw [hpair.2.2.2.1]; omega⟩)
  exact TransGen.trans_right hp (hw₀q.trans hqm)

/-- **Mate protection, message revisit**: when a send revisits, the write of a completed pair is
deleted only together with its read. -/
theorem mate_protect_revS (h : ReachE M tie P c) {s r : Ev Q}
    (hn : M.nextE P c.G = some s) (hs : s.IsSend) (hg : RevGuard tie (c.add s none none none) r s)
    {q m : Ev Q} (hpair : P.RMW c.G q m) (hm : m ∈ (c.add s none none none).del r s) :
    q ∈ (c.add s none none none).del r s := by
  obtain ⟨hn', -⟩ := schedSel_nextE.nextEv_of_next hn
  rcases mate_protect_core (ReachE.sound h) h.pairOrd_pendOrd.1 hn' hg hpair hm with hqr | h'
  · exfalso
    rcases hg.target with ⟨hR, -⟩ | ⟨x, -, hw⟩
    · exact hpair.2.2.2.2.1.not_isRecv (hqr ▸ hR)
    · exact hw.isWrite.not_isSend hs
  · exact h'

/-- **Mate protection, write revisit**: when a write revisits `r`, the write of a completed pair
is deleted only together with its read, or its read is `r` (which becomes pending). -/
theorem mate_protect_revW (h : ReachE M tie P c) {w r : Ev Q}
    (hn : M.nextE P c.G = some w) {x : Loc} (_hw : w.IsWriteOf x)
    (hg : RevGuard tie (c.add w none none none) r w) {q m : Ev Q} (hpair : P.RMW c.G q m)
    (hm : m ∈ (c.add w none none none).del r w) :
    q = r ∨ q ∈ (c.add w none none none).del r w := by
  obtain ⟨hn', -⟩ := schedSel_nextE.nextEv_of_next hn
  exact mate_protect_core (ReachE.sound h) h.pairOrd_pendOrd.1 hn' hg hpair hm
/-- **(P7') under deferral**, for every scheduler with the mate rule. -/
theorem pendingN (hσ : SchedE M P next) (h : ReachN M tie next c) {r w : Ev Q}
    (hm : P.Mate c.G r w) :
    (∀ r' w', P.Mate c.G r' w' → r' = r ∧ w' = w) ∧ next c.G = some w ∧
      (c.order.getLast? = some r ∨ ∃ w₀, c.order.getLast? = some w₀ ∧ c.G.mrf r = some (.w w₀)) := by
  have hpe := (h.pairOrd_pendOrd hσ).2
  refine ⟨(hpe r w hm).1, next_of_mate hσ hpe hm, ?_⟩
  rcases (hpe r w hm).2 with hl | ⟨w₀, hl, hmrf, -⟩
  · exact Or.inl hl
  · exact Or.inr ⟨w₀, hl, hmrf⟩

/-- **Ordering around a pair**, for every scheduler with the mate rule. -/
theorem pair_order_betweenN (hσ : SchedE M P next) (h : ReachN M tie next c) {q m : Ev Q}
    (hpair : P.RMW c.G q m) {y : Ev Q} (hq : c.order.Before q y) (hy : c.order.Before y m) :
    c.G.porf y m := by
  obtain ⟨hc, hpo, -⟩ := h.invE_pairOrd_pendOrd hσ
  obtain ⟨w₀, hmrf, -, hp⟩ := hpo q m hpair y ((hc.mem y).mp hq.2.1) hq.2.2 hy.2.2
  have hw₀q : c.G.porf w₀ q := TransGen.single (Or.inr (Or.inr ⟨hpair.1, hmrf⟩))
  have hqm : c.G.porf q m :=
    TransGen.single (Or.inl ⟨hpair.1, hpair.2.1, hpair.2.2.1.symm, by rw [hpair.2.2.2.1]; omega⟩)
  exact TransGen.trans_right hp (hw₀q.trans hqm)

/-- **Mate protection, message revisit**, for every scheduler with the mate rule. -/
theorem mate_protect_revSN (hσ : SchedE M P next) (h : ReachN M tie next c) {s r : Ev Q}
    (hn : next c.G = some s) (hs : s.IsSend) (hg : RevGuard tie (c.add s none none none) r s)
    {q m : Ev Q} (hpair : P.RMW c.G q m) (hm : m ∈ (c.add s none none none).del r s) :
    q ∈ (c.add s none none none).del r s := by
  obtain ⟨hn', -⟩ := hσ.schedSel.nextEv_of_next hn
  obtain ⟨hc, hpo, -⟩ := h.invE_pairOrd_pendOrd hσ
  rcases mate_protect_core hc hpo hn' hg hpair hm with hqr | h'
  · exfalso
    rcases hg.target with ⟨hR, -⟩ | ⟨x, -, hw⟩
    · exact hpair.2.2.2.2.1.not_isRecv (hqr ▸ hR)
    · exact hw.isWrite.not_isSend hs
  · exact h'

/-- **Mate protection, write revisit**, for every scheduler with the mate rule. -/
theorem mate_protect_revWN (hσ : SchedE M P next) (h : ReachN M tie next c) {w r : Ev Q}
    (hn : next c.G = some w) (hg : RevGuard tie (c.add w none none none) r w) {q m : Ev Q}
    (hpair : P.RMW c.G q m) (hm : m ∈ (c.add w none none none).del r w) :
    q = r ∨ q ∈ (c.add w none none none).del r w := by
  obtain ⟨hn', -⟩ := hσ.schedSel.nextEv_of_next hn
  obtain ⟨hc, hpo, -⟩ := h.invE_pairOrd_pendOrd hσ
  exact mate_protect_core hc hpo hn' hg hpair hm

/-! ### No completed pair straddles the base of a deferral -/

/-- Two events at the same place of a thread whose labels the program gives after equal traces
are equal. -/
theorem Ev.eq_of_step {R : Program Q} {a b : Ev Q} {u u' : List (Option Val)}
    (ha : R.step a.tid u = some a.lab) (hb : R.step b.tid u' = some b.lab) (ht : a.tid = b.tid)
    (hi : a.idx = b.idx) (hu : u = u') : a = b := by
  rw [hu, ht] at ha
  have hl := Option.some.inj (ha.symm.trans hb)
  obtain ⟨t, i, l⟩ := a
  obtain ⟨t', i', l'⟩ := b
  simp only at ht hi hl
  subst ht hi hl
  rfl

/-- Two events of executions at the same place of a thread with the same trace below them are
equal. -/
theorem Ev.eq_of_exec {R : Program Q} {G G' : Graph Q} (hE : R.Exec G) (hE' : R.Exec G')
    {a b : Ev Q} (ha : a ∈ G.events) (hb : b ∈ G'.events) (ht : a.tid = b.tid)
    (hi : a.idx = b.idx)
    (htr : G.traceBefore R.init a.tid a.idx = G'.traceBefore R.init b.tid b.idx) : a = b :=
  Ev.eq_of_step (hE a ha) (hE' b hb) ht hi htr

/-- An event whose label the program gives after the trace of its thread is the next event. -/
theorem nextEv_of_step {R : Program Q} {G : Graph Q} {m : Ev Q} (hcnt : G.cnt m.tid = m.idx)
    (h : R.step m.tid (G.traceBefore R.init m.tid m.idx) = some m.lab) :
    R.nextEv G m.tid = some m := by
  unfold Program.nextEv Graph.trace
  rw [hcnt, h]
  rcases m with ⟨t, i, l⟩
  rfl

/-- The core of the base exclusion: no exclusive read in `G_p` is followed in its thread by a
write outside `G_p` that is not `p₀` (`m` is given by its label after the trace of its thread).
For every scheduler with the mate rule. -/
theorem base_excl_coreN (hσ : SchedE M P next) {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ q m : Ev Q}
    (hn₀ : next c₀.G = some r₀) (hr₀ : ¬ r₀.IsWrite) (hc₀ : c₀.G.Wf)
    (hE₀ : P.Exec c₀.G) (hGt : Gt.Wf) (hEt : P.Exec Gt) (ht₀ : c₀.G.IsPrefixOf Gt)
    (hc : c.G.Wf) (hb : c₀.G.IsPrefixOf c.G) (hX : X.Wf)
    (hpX : (prefixExt c₀.G Gt p₀).IsPrefixOf X) (hcX : c.G.IsPrefixOf X)
    (hq : q ∈ (prefixExt c₀.G Gt p₀).events) (hqc : q ∈ c.G.events) (hRd : q.IsRead)
    (hXq : P.IsEx c.G q) (hmt : m.tid = q.tid) (hmi : m.idx = q.idx + 1) (hmW : m.IsWrite)
    (hlab : P.step m.tid (c.G.traceBefore P.init m.tid m.idx) = some m.lab)
    (hXm : P.ex m.tid (c.G.traceBefore P.init m.tid m.idx) = true)
    (hmc : ∀ y ∈ c.G.events, y.tid = m.tid → y.idx = m.idx → y = m) (hmp : m ≠ p₀)
    (hm : m ∉ (prefixExt c₀.G Gt p₀).events) : False := by
  have hsub := ht₀.events_subset
  rcases (mem_prefixExt hsub).mp hq with hq₀ | ⟨hqt, hqp⟩
  · -- the read is in `c₀`: the pair is prospective there
    have hm₀ : m ∉ c₀.G.events := fun h => hm ((mem_prefixExt hsub).mpr (Or.inl h))
    have hlow : ∀ y : Ev Q, y.tid = q.tid → y.idx < q.idx + 1 →
        ((y ∈ c₀.G.events ↔ y ∈ c.G.events) ∧ (y ∈ c₀.G.events →
          c₀.G.rf y = c.G.rf y ∧ c₀.G.mrf y = c.G.mrf y ∧ c₀.G.nd y = c.G.nd y)) := by
      intro y hyt hyi
      refine ⟨⟨fun h => hb.events_subset h, fun hy => ?_⟩, fun hy =>
        ⟨hb.rf_eq hy, hb.mrf_eq hy, hb.nd_eq hy⟩⟩
      rcases Nat.lt_or_ge y.idx q.idx with hlt | hge
      · have hpo : c.G.porfStep y q := Or.inl ⟨hy, hqc, hyt, hlt⟩
        have := hb.closed_events hpo (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hqc, hq₀⟩))
        exact (Finset.mem_inter.mp (Finset.mem_coe.mp this)).2
      · rw [hc.idx_inj y hy q hqc hyt (by omega)]
        exact hq₀
    have hcnt : c₀.G.cnt q.tid = q.idx + 1 := by
      have h1 := hc₀.idx_lt_cnt hq₀
      by_contra hne
      obtain ⟨y, hy, hyt, hyi⟩ := (hc₀.exists_idx_iff q.tid (q.idx + 1)).mpr (by omega)
      have := hmc y (hb.events_subset hy) (hyt.trans hmt.symm) (by omega)
      exact hm₀ (this ▸ hy)
    have htr : ∀ {i}, i ≤ q.idx + 1 →
        c₀.G.traceBefore P.init q.tid i = c.G.traceBefore P.init q.tid i := fun hi =>
      traceBefore_congr_thread fun y hyt hyi => hlow y hyt (by omega)
    have hnm : P.nextEv c₀.G m.tid = some m := by
      have h1 : c₀.G.traceBefore P.init m.tid m.idx = c.G.traceBefore P.init m.tid m.idx := by
        rw [hmt, hmi]
        exact htr le_rfl
      refine nextEv_of_step (by rw [hmt, hcnt, hmi]) ?_
      rw [h1]
      exact hlab
    have hmate : P.Mate c₀.G q m := by
      refine ⟨hq₀, hRd, ?_, ?_, hmt ▸ hnm, hmi, hmW, ?_⟩
      · unfold XProg.IsEx
        rw [htr (by omega)]
        exact hXq
      · exact hmt ▸ tid_mem_of_nextEv hc₀ hE₀ hnm
      · unfold Graph.trace
        rw [hmt, hcnt, htr le_rfl, ← hmi, ← hmt]
        exact hXm
    exact hr₀ (isWrite_of_next_of_mate hσ hn₀ hmate)
  · -- the read is causally before `p₀`: its path leaves through the write of the pair
    have hpt : (prefixExt c₀.G Gt p₀).IsPrefixOf Gt := ⟨_, closed_extSet hGt ht₀ p₀, rfl⟩
    have hinGp : ∀ y ∈ Gt.events, Gt.porf y p₀ → y ∈ (prefixExt c₀.G Gt p₀).events :=
      fun y hy h => (mem_prefixExt hsub).mpr (Or.inr ⟨hy, h⟩)
    obtain ⟨y, hqy, -⟩ := TransGen.head'_iff.mp hqp
    have hy : Gt.po q y := by
      rcases hqy with h | ⟨-, hrf⟩ | ⟨-, hmr⟩
      · exact h
      · exact absurd (hGt.rf_match _ _ hrf).isSend hRd.not_isSend
      · obtain ⟨-, x, -, hx⟩ := hGt.mrf_mem _ _ hmr
        exact absurd hx.isWrite hRd.not_isWrite
    obtain ⟨m', hm', hm't, hm'i⟩ := (hGt.exists_idx_iff q.tid (q.idx + 1)).mpr (by
      have := hGt.idx_lt_cnt hy.2.1
      rw [← hy.2.2.1] at this
      have := hy.2.2.2
      omega)
    -- the events of the thread up to the read agree in `c.G` and `G_t`
    have hlowGt : ∀ y ∈ Gt.events, y.tid = q.tid → y.idx ≤ q.idx →
        y ∈ (prefixExt c₀.G Gt p₀).events := fun y hy hyt hyi => by
      rcases Nat.lt_or_ge y.idx q.idx with hlt | hge
      · exact hinGp y hy (TransGen.head (Or.inl ⟨hy, hqt, hyt, hlt⟩) hqp)
      · rw [hGt.idx_inj y hy q hqt hyt (by omega)]
        exact hq
    have hlow : ∀ y : Ev Q, y.tid = q.tid → y.idx < q.idx + 1 →
        ((y ∈ c.G.events ↔ y ∈ Gt.events) ∧ (y ∈ c.G.events →
          c.G.rf y = Gt.rf y ∧ c.G.mrf y = Gt.mrf y ∧ c.G.nd y = Gt.nd y)) := by
      intro y hyt hyi
      have hmemGp : y ∈ c.G.events → y ∈ (prefixExt c₀.G Gt p₀).events := fun hy => by
        obtain ⟨y', hy', hy't, hy'i⟩ := (hGt.exists_idx_iff q.tid y.idx).mpr (by
          have := hGt.idx_lt_cnt hqt
          omega)
        have hy'p := hlowGt y' hy' hy't (by omega)
        rw [hX.idx_inj y (hcX.events_subset hy) y' (hpX.events_subset hy'p)
          (hyt.trans hy't.symm) hy'i.symm]
        exact hy'p
      refine ⟨⟨fun hy => hpt.events_subset (hmemGp hy), fun hy => ?_⟩, fun hy => ?_⟩
      · obtain ⟨y', hy', hy't, hy'i⟩ := (hc.exists_idx_iff q.tid y.idx).mpr (by
          have := hc.idx_lt_cnt hqc
          omega)
        have hyp := hlowGt y hy hyt (by omega)
        rw [hX.idx_inj y (hpX.events_subset hyp) y' (hcX.events_subset hy')
          (hyt.trans hy't.symm) hy'i.symm]
        exact hy'
      · have hyp := hmemGp hy
        refine ⟨?_, ?_, ?_⟩
        · rw [hcX.rf_eq hy, ← hpX.rf_eq hyp, hpt.rf_eq hyp]
        · rw [hcX.mrf_eq hy, ← hpX.mrf_eq hyp, hpt.mrf_eq hyp]
        · rw [hcX.nd_eq hy, ← hpX.nd_eq hyp, hpt.nd_eq hyp]
    have hmm' : m = m' := by
      refine Ev.eq_of_step hlab (hEt m' hm') (hmt.trans hm't.symm) (hmi.trans hm'i.symm) ?_
      rw [hmt, hmi, hm't, hm'i]
      exact traceBefore_congr_thread hlow
    rcases hGt.porf_of_read hRd hm' hm't hm'i hqp with h | h
    · exact hmp (hmm'.trans h.symm)
    · exact hm (hmm' ▸ hinGp m' hm' h)

/-- The core of the base exclusion: no exclusive read in `G_p` is followed in its thread by a
write outside `G_p` that is not `p₀` (`m` is given by its label after the trace of its thread). -/
theorem base_excl_core {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ q m : Ev Q}
    (hn₀ : M.nextE P c₀.G = some r₀) (hr₀ : ¬ r₀.IsWrite) (hc₀ : c₀.G.Wf)
    (hE₀ : P.Exec c₀.G) (hGt : Gt.Wf) (hEt : P.Exec Gt) (ht₀ : c₀.G.IsPrefixOf Gt)
    (hc : c.G.Wf) (hb : c₀.G.IsPrefixOf c.G) (hX : X.Wf)
    (hpX : (prefixExt c₀.G Gt p₀).IsPrefixOf X) (hcX : c.G.IsPrefixOf X)
    (hq : q ∈ (prefixExt c₀.G Gt p₀).events) (hqc : q ∈ c.G.events) (hRd : q.IsRead)
    (hXq : P.IsEx c.G q) (hmt : m.tid = q.tid) (hmi : m.idx = q.idx + 1) (hmW : m.IsWrite)
    (hlab : P.step m.tid (c.G.traceBefore P.init m.tid m.idx) = some m.lab)
    (hXm : P.ex m.tid (c.G.traceBefore P.init m.tid m.idx) = true)
    (hmc : ∀ y ∈ c.G.events, y.tid = m.tid → y.idx = m.idx → y = m) (hmp : m ≠ p₀)
    (hm : m ∉ (prefixExt c₀.G Gt p₀).events) : False :=
  base_excl_coreN (schedE_nextE M P) hn₀ hr₀ hc₀ hE₀ hGt hEt ht₀ hc hb hX hpX hcX hq hqc hRd hXq hmt hmi hmW hlab hXm hmc hmp hm

/-- **No completed pair straddles the base of a deferral.** Let `r₀`, a non-write, be the event
chosen by the scheduler in `c₀`, `p₀` its source in `G_t`, `G_p = PrefixExtension(c₀.G, G_t, p₀)`, and
`c` a configuration with `c₀.G ⊑ c.G` whose graph and `G_p` are prefixes of a graph `X`, with
`p₀ ∉ c`. Then no completed pair of `c` has its read in `G_p` and its write outside `G_p`. If the
read is in `c₀`, it is the last event of its thread there and the pair is prospective in `c₀`,
so the scheduler chooses a write. Otherwise the read is causally before `p₀` in `G_t`; a causal path out
of a read passes through the next event of its thread, which is the write of the pair; so the
write is `p₀` or in `G_p`.
For every scheduler with the mate rule. -/
theorem base_pair_exclN (hσ : SchedE M P next) {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ q m : Ev Q}
    (hn₀ : next c₀.G = some r₀) (hr₀ : ¬ r₀.IsWrite) (hc₀ : c₀.G.Wf)
    (hE₀ : P.Exec c₀.G) (hGt : Gt.Wf) (hEt : P.Exec Gt) (ht₀ : c₀.G.IsPrefixOf Gt)
    (hc : c.G.Wf) (hE : P.Exec c.G) (hb : c₀.G.IsPrefixOf c.G) (hX : X.Wf)
    (hpX : (prefixExt c₀.G Gt p₀).IsPrefixOf X) (hcX : c.G.IsPrefixOf X)
    (hp₀ : p₀ ∉ c.G.events) (hq : q ∈ (prefixExt c₀.G Gt p₀).events)
    (hm : m ∉ (prefixExt c₀.G Gt p₀).events) (hpair : P.RMW c.G q m) : False := by
  obtain ⟨hqc, hmc, hmt, hmi, hRd, hmW, hXq, hXm⟩ := id hpair
  exact base_excl_coreN hσ hn₀ hr₀ hc₀ hE₀ hGt hEt ht₀ hc hb hX hpX hcX hq hqc hRd hXq hmt hmi hmW
    (hE m hmc) hXm (fun y hy hyt hyi => hc.idx_inj y hy m hmc hyt hyi)
    (fun h => hp₀ (h ▸ hmc)) hm

/-- **No completed pair straddles the base of a deferral.** Let `r₀`, a non-write, be the event
chosen by `nextE` in `c₀`, `p₀` its source in `G_t`, `G_p = PrefixExtension(c₀.G, G_t, p₀)`, and
`c` a configuration with `c₀.G ⊑ c.G` whose graph and `G_p` are prefixes of a graph `X`, with
`p₀ ∉ c`. Then no completed pair of `c` has its read in `G_p` and its write outside `G_p`. If the
read is in `c₀`, it is the last event of its thread there and the pair is prospective in `c₀`,
so `nextE` chooses a write. Otherwise the read is causally before `p₀` in `G_t`; a causal path out
of a read passes through the next event of its thread, which is the write of the pair; so the
write is `p₀` or in `G_p`. -/
theorem base_pair_excl {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ q m : Ev Q}
    (hn₀ : M.nextE P c₀.G = some r₀) (hr₀ : ¬ r₀.IsWrite) (hc₀ : c₀.G.Wf)
    (hE₀ : P.Exec c₀.G) (hGt : Gt.Wf) (hEt : P.Exec Gt) (ht₀ : c₀.G.IsPrefixOf Gt)
    (hc : c.G.Wf) (hE : P.Exec c.G) (hb : c₀.G.IsPrefixOf c.G) (hX : X.Wf)
    (hpX : (prefixExt c₀.G Gt p₀).IsPrefixOf X) (hcX : c.G.IsPrefixOf X)
    (hp₀ : p₀ ∉ c.G.events) (hq : q ∈ (prefixExt c₀.G Gt p₀).events)
    (hm : m ∉ (prefixExt c₀.G Gt p₀).events) (hpair : P.RMW c.G q m) : False :=
  base_pair_exclN (schedE_nextE M P) hn₀ hr₀ hc₀ hE₀ hGt hEt ht₀ hc hE hb hX hpX hcX hp₀ hq hm hpair

/-- **No prospective pair straddles the base of a deferral**: the same for a prospective pair
`(q, e)` of `c` whose write `e` is neither `p₀` nor in `G_p`.
For every scheduler with the mate rule. -/
theorem base_mate_exclN (hσ : SchedE M P next) {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ q e : Ev Q}
    (hn₀ : next c₀.G = some r₀) (hr₀ : ¬ r₀.IsWrite) (hc₀ : c₀.G.Wf)
    (hE₀ : P.Exec c₀.G) (hGt : Gt.Wf) (hEt : P.Exec Gt) (ht₀ : c₀.G.IsPrefixOf Gt)
    (hc : c.G.Wf) (hb : c₀.G.IsPrefixOf c.G) (hX : X.Wf)
    (hpX : (prefixExt c₀.G Gt p₀).IsPrefixOf X) (hcX : c.G.IsPrefixOf X)
    (hq : q ∈ (prefixExt c₀.G Gt p₀).events) (hmate : P.Mate c.G q e) (hes : e ≠ p₀)
    (he : e ∉ (prefixExt c₀.G Gt p₀).events) : False := by
  obtain ⟨hqc, hRd, hXq, -, hn, hi, hW, hf⟩ := hmate
  have ht : e.tid = q.tid := nextEv_tid hn
  have hn' : P.nextEv c.G e.tid = some e := by rw [ht]; exact hn
  have hcnt : c.G.cnt e.tid = e.idx := (P.idx_of_nextEv hn').symm
  have hlab : P.step e.tid (c.G.traceBefore P.init e.tid e.idx) = some e.lab := by
    have h := hn'
    unfold Program.nextEv at h
    obtain ⟨l, hl, hle⟩ := Option.map_eq_some_iff.mp h
    have hel : e.lab = l := by rw [← hle]
    rw [hel, ← hcnt]
    exact hl
  refine base_excl_coreN hσ hn₀ hr₀ hc₀ hE₀ hGt hEt ht₀ hc hb hX hpX hcX hq hqc hRd hXq ht hi hW hlab
    ?_ ?_ hes he
  · rw [← hcnt]
    exact hf
  · intro y hy hyt hyi
    have := hc.idx_lt_cnt hy
    rw [hyt, hyi, hcnt] at this
    exact absurd this (lt_irrefl _)

/-- **No prospective pair straddles the base of a deferral**: the same for a prospective pair
`(q, e)` of `c` whose write `e` is neither `p₀` nor in `G_p`. -/
theorem base_mate_excl {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ q e : Ev Q}
    (hn₀ : M.nextE P c₀.G = some r₀) (hr₀ : ¬ r₀.IsWrite) (hc₀ : c₀.G.Wf)
    (hE₀ : P.Exec c₀.G) (hGt : Gt.Wf) (hEt : P.Exec Gt) (ht₀ : c₀.G.IsPrefixOf Gt)
    (hc : c.G.Wf) (hb : c₀.G.IsPrefixOf c.G) (hX : X.Wf)
    (hpX : (prefixExt c₀.G Gt p₀).IsPrefixOf X) (hcX : c.G.IsPrefixOf X)
    (hq : q ∈ (prefixExt c₀.G Gt p₀).events) (hmate : P.Mate c.G q e) (hes : e ≠ p₀)
    (he : e ∉ (prefixExt c₀.G Gt p₀).events) : False :=
  base_mate_exclN (schedE_nextE M P) hn₀ hr₀ hc₀ hE₀ hGt hEt ht₀ hc hb hX hpX hcX hq hmate hes he

end Steps

end Mixed.Pf
