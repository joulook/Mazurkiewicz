import Mazurkiewicz.Mixed.Proof.Frozen

/-!
# Mixed: paths, containment, frozen causal pasts (Must's `OptimalUnique.lean`, part 1)

Mirrors `Must/OptimalUnique.lean` lines 38–498: indexed paths (`pt`), containment with the
same sources (`Sub`, now with memory sources and the restricted `co` order), the frozen causal
past of a protected event (`StepSeq.prot_frozen`), the invariant `AfterJ` of the event added
after a frozen configuration, `first_step_nr` (the first step from a frozen configuration is a
non-revisit step: `StepNR`), `Replay.split`, `mem_insert_del_iff`, `cons_delList`.
`Must.exists_switch`, `Must.rtg_lift` are used directly.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M M' : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop}

/-! ### Paths as lists of configurations -/

theorem StepSeqN.invE (hS : SchedSel M P pend next) {c c₁ : Config Q} {S : List (Config Q)}
    (h : StepSeqN M tie next c S c₁) (hc : c.InvE M P) : c₁.InvE M P ∧ ∀ d ∈ S, d.InvE M P :=
  StepSeqN.preserve (I := fun d => d.InvE M P) (fun _ _ hs hd => StepN.invE hS hs hd) h hc

namespace StepSeqN

variable {c d : Config Q} {πs : List (Config Q)}

theorem getElem_length (h : StepSeqN M tie next c πs d) :
    (c :: πs)[πs.length]'(by simp) = d := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem step (h : StepSeqN M tie next c πs d) {i : ℕ} (hi : i < πs.length) :
    StepN M tie next ((c :: πs)[i]'(by simp; omega)) (πs[i]) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hs _ ih =>
    change StepN M tie next _ _ at hs
    rcases i with _ | i
    · simpa using hs
    · simpa using ih (i := i) (by simpa using hi)

theorem drop (h : StepSeqN M tie next c πs d) {i : ℕ} (hi : i ≤ πs.length) :
    StepSeqN M tie next ((c :: πs)[i]'(by simp; omega)) (πs.drop i) d := by
  induction h generalizing i with
  | nil => rw [List.length_nil, Nat.le_zero] at hi; subst hi; exact .nil _
  | cons hs h' ih =>
    change StepN M tie next _ _ at hs
    rcases i with _ | i
    · exact .cons hs h'
    · simpa using ih (i := i) (by simpa using hi)

theorem take (h : StepSeqN M tie next c πs d) {i : ℕ} (hi : i ≤ πs.length) :
    StepSeqN M tie next c (πs.take i) ((c :: πs)[i]'(by simp; omega)) := by
  induction h generalizing i with
  | nil => rw [List.length_nil, Nat.le_zero] at hi; subst hi; exact .nil _
  | cons hs h' ih =>
    change StepN M tie next _ _ at hs
    rcases i with _ | i
    · exact .nil _
    · simpa using StepSeqN.cons hs (ih (i := i) (by simpa using hi))

theorem inv_at (hS : SchedSel M P pend next) (h : StepSeqN M tie next c πs d) (hc : c.InvE M P) {i : ℕ} (hi : i ≤ πs.length) :
    ((c :: πs)[i]'(by simp; omega)).InvE M P := by
  rcases i with _ | i
  · exact hc
  · exact (StepSeqN.invE hS h hc).2 _ (List.getElem_mem _)

theorem getElem_of_prefix {S : List (Config Q)} {c' : Config Q} (h : StepSeqN M tie next c S c')
    (hp : S <+: πs) : (c :: πs)[S.length]'(by simp; have := hp.length_le; omega) = c' := by
  obtain ⟨R, rfl⟩ := hp
  have e1 : (c :: (S ++ R))[S.length]'(by simp; omega) =
      ((c :: S) ++ R)[S.length]'(by simp; omega) := rfl
  rw [e1, List.getElem_append_left (by simp)]
  exact h.getElem_length

end StepSeqN

/-- The `i`-th configuration of `c :: πs` (`c` itself beyond the end). -/
abbrev pt (c : Config Q) (πs : List (Config Q)) (i : ℕ) : Config Q := (c :: πs).getD i c

theorem pt_eq {c : Config Q} {πs : List (Config Q)} {i : ℕ} (hi : i ≤ πs.length) :
    pt c πs i = (c :: πs)[i]'(by simp; omega) :=
  by unfold pt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl

theorem pt_zero {c : Config Q} {πs : List (Config Q)} : pt c πs 0 = c := rfl

namespace StepSeqN

variable {c d : Config Q} {πs : List (Config Q)}

theorem step' (h : StepSeqN M tie next c πs d) {i : ℕ} (hi : i < πs.length) :
    StepN M tie next (pt c πs i) (pt c πs (i + 1)) := by
  rw [pt_eq hi.le, pt_eq hi]
  simpa using h.step hi

theorem pt_last (h : StepSeqN M tie next c πs d) : pt c πs πs.length = d := by
  rw [pt_eq le_rfl]
  exact h.getElem_length

theorem pt_inv (hS : SchedSel M P pend next) (h : StepSeqN M tie next c πs d) (hc : c.InvE M P) {i : ℕ} (hi : i ≤ πs.length) :
    (pt c πs i).InvE M P := by
  rw [pt_eq hi]
  exact h.inv_at hS hc hi

theorem segment (h : StepSeqN M tie next c πs d) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ πs.length) :
    ∃ S, StepSeqN M tie next (pt c πs i) S (pt c πs k) := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨[], .nil _⟩
  | succ k _ ih =>
    obtain ⟨S, hS⟩ := ih (by omega)
    exact ⟨_, hS.append (.single (h.step' (by omega)))⟩

theorem segment_take (h : StepSeqN M tie next c πs d) {k : ℕ} (hk : k ≤ πs.length) :
    StepSeqN M tie next c (πs.take k) (pt c πs k) := by
  rw [pt_eq hk]
  exact h.take hk

theorem pt_mem_take {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ πs.length) :
    pt c πs i ∈ πs.take j := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [pt_eq (by omega)]
  simp only [List.getElem_cons_succ]
  exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

/-- Every configuration of a segment `[i, k]` of a path is in a sequence from `pt i`. -/
theorem segment_mem (h : StepSeqN M tie next c πs d) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ πs.length) :
    ∃ S, StepSeqN M tie next (pt c πs i) S (pt c πs k) ∧
      ∀ d' ∈ S, ∃ m, i < m ∧ m ≤ k ∧ d' = pt c πs m := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨[], .nil _, fun _ h => absurd h List.not_mem_nil⟩
  | succ k hik ih =>
    obtain ⟨S, hS, hm⟩ := ih (by omega)
    refine ⟨_, hS.append (.single (h.step' (by omega))), fun d' hd' => ?_⟩
    rcases List.mem_append.mp hd' with hd' | hd'
    · obtain ⟨m, h1, h2, h3⟩ := hm d' hd'
      exact ⟨m, h1, by omega, h3⟩
    · rw [List.mem_singleton] at hd'
      exact ⟨k + 1, by omega, le_rfl, hd'⟩

end StepSeqN

theorem pt_succ_eq {c : Config Q} {πs : List (Config Q)} {i : ℕ} (hi : i < πs.length) :
    pt c πs (i + 1) = πs[i] := by
  rw [pt_eq hi]
  rfl

theorem take_succ_pt {c : Config Q} {πs : List (Config Q)} {i : ℕ} (hi : i < πs.length) :
    πs.take i ++ [pt c πs (i + 1)] = πs.take (i + 1) := by
  rw [pt_succ_eq hi, List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

theorem pt_append {c c₁ : Config Q} {S πs : List (Config Q)}
    (hc₁ : pt c (S ++ πs) S.length = c₁) {i : ℕ} (hi : i ≤ πs.length) :
    pt c (S ++ πs) (S.length + i) = pt c₁ πs i := by
  rcases i with _ | i
  · simpa using hc₁
  · rw [pt_eq (by simp; omega), pt_eq hi]
    have e1 : (c :: (S ++ πs))[S.length + (i + 1)]'(by simp; omega) =
        (S ++ πs)[S.length + i]'(by simp; omega) := rfl
    rw [e1, List.getElem_append_right (by omega)]
    simp

/-! ### Containment with the same sources and the same restricted coherence -/

/-- `X` is contained in `G` with the same sources and outcomes, and `G`'s coherence restricted
to `X` is `X`'s. -/
def Sub (X G : Graph Q) : Prop :=
  (∀ x ∈ X.events, x ∈ G.events ∧ G.rf x = X.rf x ∧ G.mrf x = X.mrf x ∧ G.nd x = X.nd x) ∧
    ∀ l, (G.co l).filter (fun z => decide (z ∈ X.events)) = X.co l

theorem Graph.IsPrefixOf.sub {X G : Graph Q} (hG : G.Supp) (h : X.IsPrefixOf G) : Sub X G :=
  ⟨fun _ hx => ⟨h.events_subset hx, (h.rf_eq hx).symm, (h.mrf_eq hx).symm, (h.nd_eq hx).symm⟩,
    fun l => (h.co_eq hG l).symm⟩

theorem Pfx.sub {X G : Graph Q} (h : Pfx M P X G) : Sub X G :=
  h.pre.sub h.wf'.supp

theorem Sub.refl (G : Graph Q) (hG : G.Supp) : Sub G G :=
  ⟨fun _ hx => ⟨hx, rfl, rfl, rfl⟩, fun l => List.filter_eq_self.mpr fun z hz => by
    simp [hG.2 l z hz]⟩

theorem Sub.trans {X Y G : Graph Q} (h₁ : Sub X Y) (h₂ : Sub Y G) : Sub X G := by
  refine ⟨fun x hx => ?_, fun l => ?_⟩
  · have h := h₁.1 x hx
    have h' := h₂.1 x h.1
    exact ⟨h'.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
  · rw [← h₁.2 l, ← h₂.2 l, List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    by_cases hz : z ∈ X.events
    · simp [hz, (h₁.1 z hz).1]
    · simp [hz]

theorem Sub.porf_of {X G : Graph Q} (h : Sub X G) (hX : X.Wf) (hG : G.Wf) {a b : Ev Q}
    (hab : G.porf a b) (hb : b ∈ X.events) : X.porf a b := by
  have step : ∀ {u v : Ev Q}, G.porfStep u v → v ∈ X.events → X.porfStep u v ∧ u ∈ X.events := by
    intro u v huv hv
    rcases huv with hpo | ⟨-, hrf⟩ | ⟨-, hm⟩
    · obtain ⟨y, hy, hyt, hyi⟩ := (hX.exists_idx_iff v.tid u.idx).mpr
        (lt_of_lt_of_le hpo.2.2.2 (hX.idx_lt_cnt hv).le)
      have hyu : y = u := hG.idx_inj y (h.1 y hy).1 u hpo.1 (hyt.trans hpo.2.2.1.symm) hyi
      subst hyu
      exact ⟨Or.inl ⟨hy, hv, hpo.2.2⟩, hy⟩
    · have hrf' : X.rf v = some (.snd u) := (h.1 v hv).2.1.symm.trans hrf
      exact ⟨Or.inr (Or.inl ⟨hv, hrf'⟩), hX.rf_mem _ _ hrf'⟩
    · have hm' : X.mrf v = some (.w u) := (h.1 v hv).2.2.1.symm.trans hm
      exact ⟨Or.inr (Or.inr ⟨hv, hm'⟩), (hX.mrf_mem _ _ hm').1⟩
  induction hab with
  | single huv => exact .single (step huv hb).1
  | tail _ huv ih =>
    obtain ⟨h1, h2⟩ := step huv hb
    exact .tail (ih h2) h1

theorem Sub.porf_to {X G : Graph Q} (h : Sub X G) {a b : Ev Q} (hab : X.porf a b) :
    G.porf a b := by
  have step : ∀ {u v : Ev Q}, X.porfStep u v → G.porfStep u v := by
    intro u v huv
    rcases huv with hpo | ⟨hv, hrf⟩ | ⟨hv, hm⟩
    · exact Or.inl ⟨(h.1 u hpo.1).1, (h.1 v hpo.2.1).1, hpo.2.2⟩
    · exact Or.inr (Or.inl ⟨(h.1 v hv).1, (h.1 v hv).2.1.trans hrf⟩)
    · exact Or.inr (Or.inr ⟨(h.1 v hv).1, (h.1 v hv).2.2.1.trans hm⟩)
  induction hab with
  | single huv => exact .single (step huv)
  | tail _ huv ih => exact .tail ih (step huv)

/-! ### Protected events under steps -/

variable {c c' : Config Q}

/-- A protected event keeps its sources and outcome under a step. -/
theorem StepN.src_of_prot (hS : SchedSel M P pend next) (h : StepN M tie next c c') (hc : c.InvE M P) {x : Ev Q}
    (hx : c.Prot x) : c'.G.rf x = c.G.rf x ∧ c'.G.mrf x = c.G.mrf x ∧ c'.G.nd x = c.G.nd x := by
  have hxE := hx.mem hc
  obtain ⟨e, -, hA | ⟨r, hA, hH, hg, hR, -, hread, -⟩⟩ := h.shape hS hc
  · exact hA.src x fun h' => hA.nmem (h' ▸ hxE)
  · have hxH := hA.prot hc hx
    have hxd := prot_not_del hH hg hread hxH
    have hxr : x ≠ r := fun h' => not_prot_r hH hg hread (h' ▸ hxH)
    have hxe : x ≠ e := fun h' => hA.nmem (h' ▸ hxE)
    have hxc' := (hR.mem x).mpr ⟨hxH.mem hH, hxd⟩
    obtain ⟨h1, h2⟩ := hR.src x hxc' hxr
    obtain ⟨h3, h4, h5⟩ := hA.src x hxe
    exact ⟨h1.trans h3, h2.trans h4, (hR.nd x hxc').trans h5⟩

/-- A step of causality of the successor into a protected event is one of `c`. -/
theorem StepN.porfStep_rev_of_prot (hS : SchedSel M P pend next) (h : StepN M tie next c c') (hc : c.InvE M P) {u v : Ev Q}
    (hv : c.Prot v) (huv : c'.G.porfStep u v) : c.G.porfStep u v := by
  have hvE := hv.mem hc
  obtain ⟨e, -, hA | ⟨r, hA, hH, hg, hR, -, hread, -⟩⟩ := h.shape hS hc
  · exact hA.porfStep_rev hc huv hvE
  · have hvr : v ≠ r := fun h' => not_prot_r hH hg hread (h' ▸ hA.prot hc hv)
    exact hA.porfStep_rev hc (hR.porfStep_rev huv hvr) hvE

/-- The causal past of a protected event does not grow under a step. -/
theorem StepN.porf_rev_of_prot (hS : SchedSel M P pend next) (h : StepN M tie next c c') (hc : c.InvE M P) {a b : Ev Q}
    (hb : c.Prot b) (hab : c'.G.porf a b) : c.G.porf a b := by
  induction hab with
  | single huv => exact .single (h.porfStep_rev_of_prot hS hc hb huv)
  | @tail v b' _ hvb ih =>
    have h1 := h.porfStep_rev_of_prot hS hc hb hvb
    obtain ⟨x', y, hbx, hy⟩ := hb
    exact .tail (ih ⟨x', y, .head h1 hbx, hy⟩) h1

/-- Along a sequence of steps a protected event keeps its causal past, and the events of its
causal past and itself keep their sources and outcomes (Must's `StepSeq.prot_frozen`). -/
theorem StepSeqN.prot_frozen (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) {a b : Config Q} {S : List (Config Q)}
    (h : StepSeqN M tie next a S b) (ha : a.InvE M P) {x : Ev Q} (hx : a.Prot x) :
    (∀ y, a.G.porf y x ↔ b.G.porf y x) ∧
      ∀ y, (y = x ∨ a.G.porf y x) →
        b.G.rf y = a.G.rf y ∧ b.G.mrf y = a.G.mrf y ∧ b.G.nd y = a.G.nd y := by
  induction h with
  | nil => exact ⟨fun _ => Iff.rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | @cons a₁ b₁ d₁ S₁ hs _ ih =>
    change StepN M tie next _ _ at hs
    obtain ⟨-, hxb⟩ := StepN.prot hS hT hs ha hx
    obtain ⟨ih1, ih2⟩ := ih (StepN.invE hS hs ha) hxb
    have hporf : ∀ y, a₁.G.porf y x ↔ b₁.G.porf y x := fun y =>
      ⟨fun h' => hs.porf_of_prot hS ha hx h', fun h' => hs.porf_rev_of_prot hS ha hx h'⟩
    refine ⟨fun y => (hporf y).trans (ih1 y), fun y hy => ?_⟩
    have hyp : a₁.Prot y := by
      rcases hy with rfl | hy
      · exact hx
      · obtain ⟨x', y', hxx, hb⟩ := hx
        exact ⟨x', y', hy.to_reflTransGen.trans hxx, hb⟩
    have h1 := hs.src_of_prot hS ha hyp
    have h2 := ih2 y (hy.imp id fun h' => (hporf y).mp h')
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ### The event added right after a frozen configuration -/

/-- Must's `AfterJ`, with memory sources. -/
def AfterJ (c : Config Q) (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) (x : Config Q) : Prop :=
  c.order ++ [e] <+: x.order ∧ x.G.nd e = out ∧
    ((x.G.rf e = src ∧ x.G.mrf e = msrc) ∨
      ∃ t, (x.G.rf e = some (.snd t) ∨ x.G.mrf e = some (.w t)) ∧ t ∉ c.G.events)

/-- Must's `after_frozen_step`. -/
theorem after_frozen_step {c a₁ b : Config Q} {e : Ev Q} {src : Option (Src Q)}
    {msrc : Option (MSrc Q)} {out : Option Val} (hS : SchedSel M P pend next) (hc : c.InvE M P) (hs : StepN M tie next a₁ b)
    (hai : a₁.InvE M P) (hfa : Frozen c.order.length c a₁) (hfb : Frozen c.order.length c b)
    (hJa : AfterJ c e src msrc out a₁) : AfterJ c e src msrc out b := by
  have hea : e ∈ a₁.G.events := (hai.mem e).mp (hJa.1.subset (by simp))
  obtain ⟨e', -, hA | ⟨r', hA, hH, hg, hR, -, hread, -⟩⟩ := hs.shape hS hai
  · have hee' : e ≠ e' := fun h' => hA.nmem (h' ▸ hea)
    obtain ⟨h1, h2, h3⟩ := hA.src e hee'
    refine ⟨prefix_addLike hA hJa.1, h3.trans hJa.2.1, ?_⟩
    rw [h1, h2]
    exact hJa.2.2
  · set H := a₁.add e' none none none with hHdef
    have hee' : e ≠ e' := fun h' => hA.nmem (h' ▸ hea)
    have hcsub : ∀ y ∈ c.order, y ∈ a₁.G.events := fun y hy =>
      (hai.mem y).mp ((List.prefix_append _ _).trans hJa.1 |>.subset hy)
    have hr'c : r' ∉ c.order := by
      intro hr
      have hr' : r' ∈ c.order.take c.order.length := by rwa [List.take_length]
      obtain ⟨h1, h2, -⟩ := hfb.2 r' hr'
      obtain ⟨h3, h4, -⟩ := hfa.2 r' hr'
      rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h1, ← h3] at h
        exact hA.nmem (hai.wf.rf_mem _ _ h)
      · rw [h2, ← h4] at h
        exact hA.nmem (hai.wf.mrf_mem _ _ h).1
    have hpreH : c.order ++ [e] <+: H.order := prefix_addLike hA hJa.1
    have hcH : c.order <+: H.order := (List.prefix_append _ _).trans hpreH
    have hr'pos : c.order.length ≤ H.pos r' := le_pos_of_prefix hcH hr'c
    have hkeep : ∀ y ∈ c.order ++ [e], y ∉ H.del r' e' ∧ y ≠ e' := by
      intro y hy
      refine ⟨fun hd => ?_, fun h' => hA.nmem (h' ▸ (hai.mem y).mp (hJa.1.subset hy))⟩
      have h1 := pos_lt_of_prefix hpreH hy
      have h2 := (mem_del.mp hd).2.2.1
      simp at h1
      omega
    have heH : e ∈ H.G.events := by rw [hA.events]; exact Finset.mem_insert_of_mem hea
    have hed : e ∉ H.del r' e' := (hkeep e (by simp)).1
    have heb := (hR.mem e).mpr ⟨heH, hed⟩
    refine ⟨prefix_revShape hR hpreH hkeep, ?_, ?_⟩
    · rw [hR.nd e heb]
      exact (hA.src e hee').2.2.trans hJa.2.1
    · by_cases her : e = r'
      · subst her
        refine Or.inr ⟨e', ?_, fun h' => hA.nmem (hcsub e' ((hc.mem e').mpr h'))⟩
        rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
        exacts [Or.inl h, Or.inr h]
      · obtain ⟨h1, h2⟩ := hR.src e heb her
        obtain ⟨h3, h4, -⟩ := hA.src e hee'
        rw [h1, h2, h3, h4]
        exact hJa.2.2

/-- The first step from a configuration that stays frozen is a non-revisit step (Must's
`first_step_nr`). -/
theorem first_step_nr {c p : Config Q} (hS : SchedSel M P pend next) (hc : c.InvE M P)
    (h : StepN M tie next c p)
    (hfr : ∀ y ∈ c.G.events, p.G.rf y = c.G.rf y ∧ p.G.mrf y = c.G.mrf y) : StepNRN M next c p := by
  cases h with
  | @nr e src msrc out hnr => exact Or.inl ⟨e, src, msrc, out, hnr, rfl⟩
  | @nrW e x wp hn hx hv hcons => exact Or.inr ⟨e, x, wp, hn, hx, hv, hcons, rfl⟩
  | @revS e r hn hS' hg hcons =>
    exfalso
    have hA := addLike_addN hS hc hn none none none
    have hrc : r ∈ c.G.events := by
      have := hg.mem
      rw [hA.events, Finset.mem_insert] at this
      exact this.resolve_left hg.kinds.2.2
    have hH := invS_iff.mp (guard_invS hc (hS.nextEv_of_next hn).1 (Or.inl hS')).1
    have hR := revShapeS hH hg hS'
    rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
    · rw [(hfr r hrc).1] at h
      exact hA.nmem (hc.wf.rf_mem _ _ h)
    · rw [(hfr r hrc).2] at h
      exact hA.nmem (hc.wf.mrf_mem _ _ h).1
  | @revW e r x wp hn hx hg hv hcons =>
    exfalso
    have hA := addLike_addN hS hc hn none none none
    have hrc : r ∈ c.G.events := by
      have := hg.mem
      rw [hA.events, Finset.mem_insert] at this
      exact this.resolve_left hg.kinds.2.2
    have hH := invS_iff.mp (guard_invS hc (hS.nextEv_of_next hn).1 (Or.inr hx.isWrite)).1
    have hR := revShapeW hH hg hx (by rw [hA.events]; exact Finset.mem_insert_self _ _) wp
    rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
    · rw [(hfr r hrc).1] at h
      exact hA.nmem (hc.wf.rf_mem _ _ h)
    · rw [(hfr r hrc).2] at h
      exact hA.nmem (hc.wf.mrf_mem _ _ h).1

/-- A canonical replay of a concatenation splits. -/
theorem Replay.split {G G' : Graph Q} {l₁ l₂ : List (Ev Q)}
    (h : Replay tie P G (l₁ ++ l₂) G') : ∃ Z, Replay tie P G l₁ Z ∧ Replay tie P Z l₂ G' := by
  induction l₁ generalizing G with
  | nil => exact ⟨G, .nil G, h⟩
  | cons e l ih =>
    cases h with
    | cons hs hr =>
      obtain ⟨Z, h1, h2⟩ := ih hr
      exact ⟨Z, .cons hs h1, h2⟩

/-- An event of `H` is revisited or deleted iff it is not in the replay base and is not `e`. -/
theorem mem_insert_del_iff {H : Config Q} {r e x : Ev Q} (hx : x ∈ H.G.events) (hre : r ≠ e) :
    x ∈ insert r (H.del r e) ↔ x ∉ H.base r e ∧ x ≠ e := by
  rw [mem_base, Finset.mem_insert]
  constructor
  · rintro (rfl | hd)
    · exact ⟨fun h' => h'.2.1 rfl, hre⟩
    · exact ⟨fun h' => h'.2.2.2 hd, (mem_del.mp hd).2.1⟩
  · rintro ⟨h1, h2⟩
    by_cases hxr : x = r
    · exact Or.inl hxr
    · right
      by_contra hd
      exact h1 ⟨hx, hxr, h2, hd⟩

/-- `r :: delList` is the order filtered by `Deleted ∪ {r}` (Must's `cons_delList`). -/
theorem cons_delList {H : Config Q} {r e : Ev Q} (hH : H.InvE M P) (hr : r ∈ H.G.events) :
    r :: H.delList r e = H.order.filter (fun x => decide (x ∈ insert r (H.del r e))) := by
  have hro : r ∈ H.order := (hH.mem r).mpr hr
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hro
  have hnd := hH.nodup
  rw [hsplit] at hnd
  have hrpre : r ∉ pre := fun h' => by
    have := (List.nodup_append.mp hnd).2.2 r h' r (by simp)
    exact this rfl
  have hrpost : r ∉ post := fun h' => by
    have := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    exact this h'
  have hposr : H.pos r = pre.length := by
    simp only [Config.pos, hsplit, List.idxOf_append_of_notMem hrpre, List.idxOf_cons_self,
      add_zero]
  have hpre : ∀ x ∈ pre, x ∉ H.del r e := by
    intro x hx hd
    have h1 := (mem_del.mp hd).2.2.1
    have h2 : H.pos x < pre.length := by
      simp only [Config.pos, hsplit, List.idxOf_append_of_mem hx]
      exact List.idxOf_lt_length_of_mem hx
    omega
  have hf1 : pre.filter (fun x => decide (x ∈ H.del r e)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simpa using hpre x hx
  have hf2 : pre.filter (fun x => decide (x ∈ insert r (H.del r e))) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
      exact ⟨fun h' => hrpre (h' ▸ hx), hpre x hx⟩
  have hrd : r ∉ H.del r e := fun h' => lt_irrefl _ (mem_del.mp h').2.2.1
  have hf3 : post.filter (fun x => decide (x ∈ insert r (H.del r e))) =
      post.filter (fun x => decide (x ∈ H.del r e)) :=
    List.filter_congr fun x hx => by
      have hxr : x ≠ r := fun h' => hrpost (h' ▸ hx)
      simp [hxr]
  unfold delList
  rw [hsplit, List.filter_append, List.filter_append, hf1, hf2, List.filter_cons,
    List.filter_cons, hf3]
  simp [hrd]

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- Along a sequence of steps a protected event keeps its causal past, and the events of its
causal past and itself keep their sources and outcomes (Must's `StepSeq.prot_frozen`). -/
theorem StepSeq.prot_frozen (hT : TieQ9 M tie) {a b : Config Q} {S : List (Config Q)}
    (h : StepSeq M tie P a S b) (ha : a.Inv M P) {x : Ev Q} (hx : a.Prot x) :
    (∀ y, a.G.porf y x ↔ b.G.porf y x) ∧
      ∀ y, (y = x ∨ a.G.porf y x) →
        b.G.rf y = a.G.rf y ∧ b.G.mrf y = a.G.mrf y ∧ b.G.nd y = a.G.nd y :=
  StepSeqN.prot_frozen (schedSel_nextP M.toModelX P) hT h ha hx

end Model

end Mixed.Pf

#print axioms Mixed.Pf.StepSeq.prot_frozen
#print axioms Mixed.Pf.after_frozen_step
#print axioms Mixed.Pf.first_step_nr
#print axioms Mixed.Pf.cons_delList
