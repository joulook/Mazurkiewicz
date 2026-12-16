import Mazurkiewicz.Mixed.Proof.Persist

/-!
# Mixed: Lemma A.18 (frozen prefixes), Must's `OptimalPersist.lean` with memory

`Frozen k c d`: the first `k` events of `c` are a prefix of `d`'s order and keep their message
sources, memory sources and outcomes. `no_revisit_of_prefix`: along a sequence of steps from `c`
whose end gives every event of `c` its sources of `c`, every configuration keeps `c` frozen.
The proof is Must's (induction on the frozen length, `PhaseB`), with "source" meaning the message
or the memory source; a revisited event reads the fresh revisiting send or write.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M M' : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop}

/-- A read and its source in a well-formed graph. -/
theorem Graph.Wf.reads_kind {G : Graph Q} (hG : G.Wf) {s x : Ev Q}
    (h : G.rf x = some (.snd s) ∨ G.mrf x = some (.w s)) :
    s ∈ G.events ∧ x ∈ G.events ∧ (s.IsSend ∨ s.IsWrite) ∧ (x.IsRecv ∨ x.IsRead) ∧ s ≠ x := by
  rcases h with h | h
  · have hm := hG.rf_match _ _ h
    exact ⟨hG.rf_mem _ _ h, (hG.rf_some h).1, Or.inl hm.isSend, Or.inl hm.isRecv,
      fun h' => hm.isSend.not_isRecv (h' ▸ hm.isRecv)⟩
  · obtain ⟨hs, y, hx, hw⟩ := hG.mrf_mem _ _ h
    exact ⟨hs, (hG.mrf_some h).1, Or.inr hw.isWrite, Or.inr hx.isRead,
      fun h' => hx.isRead.not_isWrite (h' ▸ hw.isWrite)⟩

namespace Config

/-- A deleted or revisited send or write has no reader in its `Previous` (lines 21). -/
theorem RevCond.no_reader {H : Config Q} {s e q : Ev Q} (hcond : RevCond tie H s e)
    (hk : s.IsSend ∨ s.IsWrite) (hq : q ∈ H.prev s e)
    (hrd : H.G.rf q = some (.snd s) ∨ H.G.mrf q = some (.w s)) (hH : H.G.Wf) : False := by
  rcases hk with hS | hW
  · rcases hrd with h | h
    · exact RevCond.of_send hcond hS q hq (hH.rf_some h).2 h
    · obtain ⟨-, y, -, hw⟩ := hH.mrf_mem _ _ h
      exact hw.isWrite.not_isSend hS
  · rcases hrd with h | h
    · exact hW.not_isSend (hH.rf_match _ _ h).isSend
    · exact RevCond.of_write hcond hW q hq h

end Config

/-- `d` keeps the first `k` events of `c` frozen. -/
def Frozen (k : ℕ) (c d : Config Q) : Prop :=
  c.order.take k <+: d.order ∧
    ∀ y ∈ c.order.take k, d.G.rf y = c.G.rf y ∧ d.G.mrf y = c.G.mrf y ∧ d.G.nd y = c.G.nd y

theorem frozen_refl (k : ℕ) (c : Config Q) : Frozen k c c :=
  ⟨List.take_prefix _ _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem pos_lt_iff_mem_take {c d : Config Q} {k : ℕ} (hk : k ≤ c.order.length)
    (hp : c.order.take k <+: d.order) {y : Ev Q} (hy : y ∈ d.order) :
    d.pos y < k ↔ y ∈ c.order.take k := by
  have hlen : (c.order.take k).length = k := List.length_take_of_le hk
  have ht : d.order.take k = c.order.take k := by
    have := List.prefix_iff_eq_take.mp hp
    rw [hlen] at this
    exact this.symm
  rw [← ht]
  exact (List.mem_take_iff_idxOf_lt hy).symm

theorem pos_lt_of_prefix {d : Config Q} {L : List (Ev Q)} (hp : L <+: d.order) {y : Ev Q}
    (hy : y ∈ L) : d.pos y < L.length := by
  obtain ⟨R, hR⟩ := hp
  simp only [Config.pos, ← hR, List.idxOf_append_of_mem hy]
  exact List.idxOf_lt_length_of_mem hy

theorem le_pos_of_prefix {d : Config Q} {L : List (Ev Q)} (hp : L <+: d.order) {y : Ev Q}
    (hy : y ∉ L) : L.length ≤ d.pos y := by
  obtain ⟨R, hR⟩ := hp
  simp only [Config.pos, ← hR, List.idxOf_append_of_notMem hy]
  omega

theorem prefix_addLike {a b : Config Q} {e : Ev Q} (hA : AddLike a b e) {pre : List (Ev Q)}
    (h : pre <+: a.order) : pre <+: b.order := by
  rw [hA.order]
  exact h.trans (List.prefix_append _ _)

theorem prefix_revShape {H c' : Config Q} {r e : Ev Q} (hR : RevShape H r e c')
    {pre : List (Ev Q)} (h : pre <+: H.order) (hk : ∀ y ∈ pre, y ∉ H.del r e ∧ y ≠ e) :
    pre <+: c'.order := by
  obtain ⟨rest, hrest⟩ := h
  refine ⟨rest.filter (fun d => decide (d ∉ H.del r e ∧ d ≠ e)) ++ [e], ?_⟩
  rw [hR.order, ← hrest, List.filter_append, List.append_assoc]
  congr 1
  refine (List.filter_eq_self.mpr fun y hy => ?_).symm
  simp [hk y hy]

section Step

variable {c : Config Q} {k : ℕ} (hk : k < c.order.length)

/-- The `(k+1)`-th event of `c` has been revisited and its old source is kept for good. -/
def PhaseB (c : Config Q) (k : ℕ) (hk : k < c.order.length) (a : Config Q) : Prop :=
  c.order.take (k + 1) <+: a.order ∧
    ¬ (a.G.rf (c.order[k]) = c.G.rf (c.order[k]) ∧ a.G.mrf (c.order[k]) = c.G.mrf (c.order[k])) ∧
    ∀ s₀, (c.G.rf (c.order[k]) = some (.snd s₀) ∨ c.G.mrf (c.order[k]) = some (.w s₀)) →
      s₀ ∈ a.G.events ∧ (s₀ ∈ c.order.take k ∨ a.Prot s₀)

include hk in
theorem mem_take_succ {y : Ev Q} :
    y ∈ c.order.take (k + 1) ↔ y ∈ c.order.take k ∨ y = c.order[k] := by
  have h : c.order.take (k + 1) = c.order.take k ++ [c.order[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]
    rfl
  rw [h, List.mem_append, List.mem_singleton]

/-- Must's `revisit_facts`, for both revisit shapes. -/
theorem revisit_facts {a b : Config Q} {e r' : Ev Q} (ha : a.InvE M P)
    (hA : AddLike a (a.add e none none none) e) (hH : (a.add e none none none).Inv Model.wfM P)
    (hg : RevGuard tie (a.add e none none none) r' e)
    (hR : RevShape (a.add e none none none) r' e b) (hbi : b.InvE M P)
    (hfa : Frozen k c a) (hfb : Frozen k c b) (hpre : c.order.take (k + 1) <+: a.order) :
    r' ∉ c.order.take k ∧ c.order.take (k + 1) <+: b.order ∧
    c.order[k] ∉ (a.add e none none none).del r' e ∧
    b.G.nd (c.order[k]) = a.G.nd (c.order[k]) ∧
    (c.order[k] ≠ r' → b.G.rf (c.order[k]) = a.G.rf (c.order[k]) ∧
      b.G.mrf (c.order[k]) = a.G.mrf (c.order[k])) := by
  set H := a.add e none none none with hHdef
  have hr'k : r' ∉ c.order.take k := by
    intro hr
    obtain ⟨h1, h2, -⟩ := hfb.2 r' hr
    obtain ⟨h3, h4, -⟩ := hfa.2 r' hr
    rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h1, ← h3] at h
      exact hA.nmem (ha.wf.rf_mem _ _ h)
    · rw [h2, ← h4] at h
      exact hA.nmem (ha.wf.mrf_mem _ _ h).1
  have hlen : k + 1 ≤ c.order.length := hk
  have hpreH : c.order.take (k + 1) <+: H.order := by rw [hA.order]; exact hpre.trans (List.prefix_append _ _)
  have hpreHk : c.order.take k <+: H.order :=
    ((List.prefix_take_le_iff hk).mpr (Nat.le_succ k)).trans hpreH
  have hr'pos : k ≤ H.pos r' := by
    by_contra hlt
    exact hr'k ((pos_lt_iff_mem_take hk.le hpreHk ((hH.mem r').mpr hg.mem)).mp (by omega))
  have hkeep : ∀ y ∈ c.order.take (k + 1), y ∉ H.del r' e ∧ y ≠ e := by
    intro y hy
    have hyo : y ∈ a.order := hpre.subset hy
    have hye : y ≠ e := fun h => hA.nmem (h ▸ (ha.mem y).mp hyo)
    refine ⟨fun hd => ?_, hye⟩
    have hyH : y ∈ H.order := by rw [hA.order]; exact List.mem_append_left _ hyo
    have h1 := (pos_lt_iff_mem_take hlen hpreH hyH).mpr hy
    have h2 := (mem_del.mp hd).2.2.1
    omega
  have hxk : c.order[k] ∈ c.order.take (k + 1) := (mem_take_succ hk).mpr (Or.inr rfl)
  have hxa : c.order[k] ∈ a.G.events := (ha.mem _).mp (hpre.subset hxk)
  have hxe : c.order[k] ≠ e := fun h => hA.nmem (h ▸ hxa)
  have hxH : c.order[k] ∈ H.G.events := by rw [hA.events]; exact Finset.mem_insert_of_mem hxa
  have hxb := (hR.mem _).mpr ⟨hxH, (hkeep _ hxk).1⟩
  refine ⟨hr'k, prefix_revShape hR hpreH hkeep, (hkeep _ hxk).1, ?_, fun hxr => ?_⟩
  · rw [hR.nd _ hxb]
    exact (hA.src _ hxe).2.2
  · obtain ⟨h1, h2⟩ := hR.src _ hxb hxr
    obtain ⟨h3, h4, -⟩ := hA.src _ hxe
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- Must's `step_phase`. -/
theorem step_phase (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) {a b : Config Q}
    (h : StepN M tie next a b) (ha : a.InvE M P)
    (hfa : Frozen k c a) (hfb : Frozen k c b) :
    (Frozen (k + 1) c a → Frozen (k + 1) c b ∨ PhaseB c k hk b) ∧
    (PhaseB c k hk a → PhaseB c k hk b) := by
  have hb := StepN.invE hS h ha
  have hxk : c.order[k] ∈ c.order.take (k + 1) := (mem_take_succ hk).mpr (Or.inr rfl)
  obtain ⟨e, -, hA | ⟨r', hA, hH, hg, hR, he, hread, -⟩⟩ := h.shape hS ha
  · have hne : ∀ y ∈ a.order, y ≠ e := fun y hy h' => hA.nmem (h' ▸ (ha.mem y).mp hy)
    constructor
    · intro hfA
      refine Or.inl ⟨prefix_addLike hA hfA.1, fun y hy => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hA.src y (hne y (hfA.1.subset hy))
      obtain ⟨h4, h5, h6⟩ := hfA.2 y hy
      exact ⟨h1.trans h4, h2.trans h5, h3.trans h6⟩
    · rintro ⟨hpre, hneq, hs₀⟩
      have hxe := hne _ (hpre.subset hxk)
      obtain ⟨h1, h2, -⟩ := hA.src _ hxe
      refine ⟨prefix_addLike hA hpre, by rwa [h1, h2], fun s₀ hs => ?_⟩
      obtain ⟨h3, h4⟩ := hs₀ s₀ hs
      refine ⟨by rw [hA.events]; exact Finset.mem_insert_of_mem h3,
        h4.imp id fun hp => hA.prot ha hp⟩
  · set H := a.add e none none none with hHdef
    have hHw := hH.wf
    constructor
    · intro hfA
      obtain ⟨-, hpreb, hxd, hnd, hsrc⟩ := revisit_facts hk ha hA hH hg hR hb hfa hfb hfA.1
      have hxa : c.order[k] ∈ a.G.events := (ha.mem _).mp (hfA.1.subset hxk)
      have hxe : c.order[k] ≠ e := fun h' => hA.nmem (h' ▸ hxa)
      obtain ⟨hfx1, hfx2, hfx3⟩ := hfA.2 _ hxk
      by_cases hxr : c.order[k] = r'
      · right
        refine ⟨hpreb, ?_, fun s₀ hs => ?_⟩
        · rintro ⟨h1, h2⟩
          rw [← hxr] at hR
          rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
          · rw [h1, ← hfx1] at h
            exact hA.nmem (ha.wf.rf_mem _ _ h)
          · rw [h2, ← hfx2] at h
            exact hA.nmem (ha.wf.mrf_mem _ _ h).1
        · have hxs₀ : a.G.rf (c.order[k]) = some (.snd s₀) ∨
              a.G.mrf (c.order[k]) = some (.w s₀) := by rwa [hfx1, hfx2]
          obtain ⟨hs₀a, -, hs₀k', -, hs₀x⟩ := ha.wf.reads_kind hxs₀
          have hs₀H : s₀ ∈ H.G.events := by rw [hA.events]; exact Finset.mem_insert_of_mem hs₀a
          have hs₀e : s₀ ≠ e := fun h' => hA.nmem (h' ▸ hs₀a)
          by_cases hs₀k : s₀ ∈ c.order.take k
          · exact ⟨(hb.mem _).mp (hfb.1.subset hs₀k), Or.inl hs₀k⟩
          · have hs₀k1 : s₀ ∉ c.order.take (k + 1) := fun h' =>
              ((mem_take_succ hk).mp h').elim hs₀k hs₀x
            have hpreH : c.order.take (k + 1) <+: H.order := by
              rw [hA.order]; exact hfA.1.trans (List.prefix_append _ _)
            have hxH : c.order[k] ∈ H.order := by
              rw [hA.order]; exact List.mem_append_left _ (hfA.1.subset hxk)
            have hxpos : H.pos (c.order[k]) < k + 1 := (pos_lt_iff_mem_take hk hpreH hxH).mpr hxk
            have hs₀pos : ¬ H.pos s₀ < k + 1 := fun h' => hs₀k1
              ((pos_lt_iff_mem_take hk hpreH ((hH.mem s₀).mpr hs₀H)).mp h')
            have hHx : H.G.rf (c.order[k]) = some (.snd s₀) ∨
                H.G.mrf (c.order[k]) = some (.w s₀) := by
              obtain ⟨h1, h2, -⟩ := hA.src _ hxe
              rwa [h1, h2]
            have hs₀d : s₀ ∉ H.del r' e := by
              intro hd
              have hxH' : c.order[k] ∈ H.G.events := by
                rw [hA.events]; exact Finset.mem_insert_of_mem hxa
              exact RevCond.no_reader (hg.cond s₀ (Finset.mem_insert_of_mem hd)) hs₀k'
                (mem_prev.mpr ⟨hxH', Or.inl (by omega)⟩) hHx hHw
            have hporf : H.G.porf s₀ e := by
              by_contra hn'
              refine hs₀d (mem_del.mpr ⟨hs₀H, hs₀e, ?_, hn'⟩)
              rw [← hxr]
              omega
            refine ⟨(hR.mem s₀).mpr ⟨hs₀H, hs₀d⟩, Or.inr ⟨e, r',
              (porf_revisit_to_e hH hg hR he hporf).to_reflTransGen, hR.bwRead hH hg⟩⟩
      · left
        obtain ⟨h1, h2⟩ := hsrc hxr
        refine ⟨hpreb, fun y hy => ?_⟩
        rcases (mem_take_succ hk).mp hy with hy | rfl
        · exact hfb.2 y hy
        · exact ⟨h1.trans hfx1, h2.trans hfx2, hnd.trans hfx3⟩
    · rintro ⟨hpre, hneq, hs₀⟩
      obtain ⟨-, hpreb, -, -, hsrc⟩ := revisit_facts hk ha hA hH hg hR hb hfa hfb hpre
      refine ⟨hpreb, ?_, fun s₀ hs => ?_⟩
      · by_cases hxr : c.order[k] = r'
        · rintro ⟨h1, h2⟩
          rw [← hxr] at hR
          rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
          · rw [h1] at h
            exact hA.nmem (hs₀ e (Or.inl h)).1
          · rw [h2] at h
            exact hA.nmem (hs₀ e (Or.inr h)).1
        · obtain ⟨h1, h2⟩ := hsrc hxr
          rwa [h1, h2]
      · obtain ⟨h1, h2⟩ := hs₀ s₀ hs
        rcases h2 with h2 | h2
        · exact ⟨(hb.mem _).mp (hfb.1.subset h2), Or.inl h2⟩
        · obtain ⟨h3, h4⟩ := h.prot hS hT ha h2
          exact ⟨h3, Or.inr h4⟩

theorem not_phaseB_of_frozen {a : Config Q} (hA : Frozen (k + 1) c a) : ¬ PhaseB c k hk a := by
  rintro ⟨-, hneq, -⟩
  have hxk : c.order[k] ∈ c.order.take (k + 1) := (mem_take_succ hk).mpr (Or.inr rfl)
  exact hneq ⟨(hA.2 _ hxk).1, (hA.2 _ hxk).2.1⟩

/-- Must's `seq_phase`. -/
theorem seq_phase (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) {a d : Config Q}
    {S : List (Config Q)} (h : StepSeqN M tie next a S d) (ha : a.InvE M P) (hfa : Frozen k c a)
    (hfS : ∀ d' ∈ S, Frozen k c d') (hph : Frozen (k + 1) c a ∨ PhaseB c k hk a) :
    (Frozen (k + 1) c a ∧ ∀ d' ∈ S, Frozen (k + 1) c d') ∨ PhaseB c k hk d := by
  induction h with
  | nil => exact hph.imp (fun h => ⟨h, fun _ h' => absurd h' List.not_mem_nil⟩) id
  | @cons a' b d' S' hs _ ih =>
    have hfb : Frozen k c b := hfS b (List.mem_cons_self ..)
    obtain ⟨hstA, hstB⟩ := step_phase hk hS hT hs ha hfa hfb
    have hphb : Frozen (k + 1) c b ∨ PhaseB c k hk b :=
      hph.elim hstA (fun hB => Or.inr (hstB hB))
    rcases ih (StepN.invE hS hs ha) hfb (fun d'' hd'' => hfS d'' (List.mem_cons_of_mem _ hd'')) hphb with
      ⟨hb1, hb2⟩ | hd
    · rcases hph with hA | hB
      · refine Or.inl ⟨hA, fun d'' hd'' => ?_⟩
        rcases List.mem_cons.mp hd'' with rfl | hd''
        · exact hb1
        · exact hb2 d'' hd''
      · exact absurd (hstB hB) (not_phaseB_of_frozen hk hb1)
    · exact Or.inr hd

end Step

/-- **Lemma A.18** (Must's `no_revisit_of_prefix`), with memory sources. -/
theorem no_revisit_of_prefixN (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) {c d : Config Q}
    {S : List (Config Q)} (hc : c.InvE M P) (h : StepSeqN M tie next c S d)
    (hfin : ∀ x ∈ c.G.events, d.G.rf x = c.G.rf x ∧ d.G.mrf x = c.G.mrf x) :
    ∀ d' ∈ S, Frozen c.order.length c d' := by
  suffices H : ∀ k ≤ c.order.length, ∀ d' ∈ S, Frozen k c d' from H _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ d' _ => ⟨by simp, fun y hy => by simp at hy⟩
  | succ k ih =>
    intro hk1
    have hk : k < c.order.length := hk1
    have hfS := ih hk.le
    rcases seq_phase hk hS hT h hc (frozen_refl k c) hfS (Or.inl (frozen_refl (k + 1) c)) with
      ⟨-, h2⟩ | hB
    · exact h2
    · exfalso
      obtain ⟨-, hneq, -⟩ := hB
      have hxc : c.order[k] ∈ c.G.events := (hc.mem _).mp (List.getElem_mem hk)
      exact hneq (hfin _ hxc)

/-- A.18 in the printed form. -/
theorem no_revisit_of_prefix'N (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) {c d : Config Q}
    {S : List (Config Q)} (hc : c.InvE M P) (h : StepSeqN M tie next c S d)
    (hfin : ∀ x ∈ c.G.events, d.G.rf x = c.G.rf x ∧ d.G.mrf x = c.G.mrf x) :
    ∀ d' ∈ S, c.order <+: d'.order ∧ ∀ x ∈ c.G.events, d'.G.rf x = c.G.rf x ∧
      d'.G.mrf x = c.G.mrf x ∧ d'.G.nd x = c.G.nd x := by
  intro d' hd'
  obtain ⟨h1, h2⟩ := no_revisit_of_prefixN hS hT hc h hfin d' hd'
  rw [List.take_length] at h1 h2
  exact ⟨h1, fun x hx => h2 x ((hc.mem x).mpr hx)⟩

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- **Lemma A.18** (Must's `no_revisit_of_prefix`), with memory sources. -/
theorem no_revisit_of_prefix (hT : TieQ9 M tie) {c d : Config Q} {S : List (Config Q)}
    (hc : c.Inv M P) (h : StepSeq M tie P c S d)
    (hfin : ∀ x ∈ c.G.events, d.G.rf x = c.G.rf x ∧ d.G.mrf x = c.G.mrf x) :
    ∀ d' ∈ S, Frozen c.order.length c d' :=
  no_revisit_of_prefixN (schedSel_nextP M.toModelX P) hT hc h hfin

/-- A.18 in the printed form. -/
theorem no_revisit_of_prefix' (hT : TieQ9 M tie) {c d : Config Q} {S : List (Config Q)}
    (hc : c.Inv M P) (h : StepSeq M tie P c S d)
    (hfin : ∀ x ∈ c.G.events, d.G.rf x = c.G.rf x ∧ d.G.mrf x = c.G.mrf x) :
    ∀ d' ∈ S, c.order <+: d'.order ∧ ∀ x ∈ c.G.events, d'.G.rf x = c.G.rf x ∧
      d'.G.mrf x = c.G.mrf x ∧ d'.G.nd x = c.G.nd x :=
  no_revisit_of_prefix'N (schedSel_nextP M.toModelX P) hT hc h hfin

end Model

end Mixed.Pf

#print axioms Mixed.Pf.no_revisit_of_prefix
#print axioms Mixed.Pf.no_revisit_of_prefix'
