import Mazurkiewicz.Mixed.Proof.Forcing

/-!
# Mixed: concrete tie-breaks satisfying Q9, and the `Model.sc` corollaries

Mirrors Must's selections (`Must.Sel`, `Must.Sel.least`, `greatest`, `ite`, `parity`,
`Sel.pick`, `Sel.pick_spec`, `Sel.pick_isSome` in `Must/Exec.lean`) and `Must.tieQ9_pick`
(`Must/AlgCompute.lean`). `Must.Sel` cannot be used as is: its selection reads a `Must.Graph`
and a `Must.Ev`, and the mixed contexts are `Mixed.Pf.Graph`s (the policy `ctx` reads the
mixed context). `Must.Sel.ofTop`, `Must.Sel.ofBot` are reused.

* `Sel.least`, `Sel.greatest`, `Sel.ctx` (least identity on contexts with an even number of
  events, greatest otherwise: Must's `parity`).
* `tieQ9_pick`: for every Boolean `consB` deciding `M.cons` on graphs with `Supp`, `T.pick consB`
  satisfies `TieQ9 M` on raw `Supp` contexts.
* `consC M`: the classical decision of `M.cons` (proof level); `tieOf M T := T.pick (consC M)`.
* For `Model.sc` and each of the three ties: soundness, completeness, `reported_iff_sem` and
  optimality, with `P.Bounded n` the only hypothesis.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-- The identity of an event, in the lexicographic order (Must's `Ev.idL`). -/
def Ev.idL (e : Ev Q) : Lex (ℕ × ℕ) := toLex (e.tid, e.idx)

/-- The sends of `X` that are consistent sources of the receive `e` (Must's `Graph.cands`). -/
def Graph.cands (consB : Graph Q → Bool) (X : Graph Q) (e : Ev Q) : Finset (Ev Q) :=
  X.S.filter (fun s => consB (X.add e (some (.snd s)) none none) = true)

/-- A selection among identities, depending on the context and the receive (Must's `Sel`). -/
structure Sel (Q : Type) where
  /-- the selection -/
  sel : Graph Q → Ev Q → Finset (Lex (ℕ × ℕ)) → Option (Lex (ℕ × ℕ))
  /-- it selects an element -/
  mem : ∀ X e I x, sel X e I = some x → x ∈ I
  /-- it selects something from a non-empty set -/
  isSome : ∀ X e I, I.Nonempty → (sel X e I).isSome

namespace Sel

/-- The least identity (Must's `Sel.least`). -/
def least : Sel Q where
  sel := fun _ _ I => Must.Sel.ofTop I.min
  mem := fun _ _ I x h => by
    cases hm : I.min with
    | top => simp [Must.Sel.ofTop, hm] at h
    | coe y =>
      have : Must.Sel.ofTop I.min = some y := by rw [hm]; rfl
      rw [this, Option.some.injEq] at h
      subst h
      exact Finset.mem_of_min hm
  isSome := fun _ _ I hI => by
    obtain ⟨y, hy⟩ := Finset.min_of_nonempty hI
    have : Must.Sel.ofTop I.min = some y := by rw [hy]; rfl
    rw [this]
    rfl

/-- The greatest identity (Must's `Sel.greatest`). -/
def greatest : Sel Q where
  sel := fun _ _ I => Must.Sel.ofBot I.max
  mem := fun _ _ I x h => by
    cases hm : I.max with
    | bot => simp [Must.Sel.ofBot, hm] at h
    | coe y =>
      have : Must.Sel.ofBot I.max = some y := by rw [hm]; rfl
      rw [this, Option.some.injEq] at h
      subst h
      exact Finset.mem_of_max hm
  isSome := fun _ _ I hI => by
    obtain ⟨y, hy⟩ := Finset.max_of_nonempty hI
    have : Must.Sel.ofBot I.max = some y := by rw [hy]; rfl
    rw [this]
    rfl

/-- Choose between two selections by a test on the context and the receive (Must's `Sel.ite`). -/
def ite (p : Graph Q → Ev Q → Bool) (A B : Sel Q) : Sel Q where
  sel := fun X e I => if p X e then A.sel X e I else B.sel X e I
  mem := fun X e I x h => by
    split_ifs at h
    · exact A.mem X e I x h
    · exact B.mem X e I x h
  isSome := fun X e I hI => by
    split_ifs
    · exact A.isSome X e I hI
    · exact B.isSome X e I hI

/-- Context-cardinality parity (Must's `Sel.parity`, the reference explorer's `TieK.ctx`): the least
identity if the context has an even number of events, the greatest otherwise. -/
def ctx : Sel Q := ite (fun X _ => decide (X.events.card % 2 = 0)) least greatest

/-- The tie-break of a selection (Must's `Sel.pick`). -/
def pick (T : Sel Q) (consB : Graph Q → Bool) : Tie Q := fun X e =>
  (T.sel X e ((X.cands consB e).image Ev.idL)).map ofLex

/-- Must's `Sel.pick_spec`. -/
theorem pick_spec (T : Sel Q) (consB : Graph Q → Bool) {X : Graph Q} {e : Ev Q}
    {id : Tid × ℕ} (h : T.pick consB X e = some id) :
    ∃ s ∈ X.S, consB (X.add e (some (.snd s)) none none) = true ∧ (s.tid, s.idx) = id := by
  unfold pick at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (T.mem _ _ _ _ hx)
  obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
  exact ⟨s, hs1, hs2, rfl⟩

/-- Must's `Sel.pick_isSome`. -/
theorem pick_isSome (T : Sel Q) (consB : Graph Q → Bool) {X : Graph Q} {e : Ev Q}
    (h : ∃ s ∈ X.S, consB (X.add e (some (.snd s)) none none) = true) :
    (T.pick consB X e).isSome := by
  obtain ⟨s, hs, hc⟩ := h
  unfold pick
  have : ((X.cands consB e).image Ev.idL).Nonempty :=
    ⟨s.idL, Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hc⟩, rfl⟩⟩
  simpa using T.isSome X e _ this

end Sel

/-- **Q9 for every selection** (Must's `tieQ9_pick`): with a Boolean test deciding `M.cons` on
graphs with `Supp`, the tie-break `T.pick consB` satisfies `TieQ9 M` on raw `Supp` contexts. -/
theorem tieQ9_pick {M : Model Q} {consB : Graph Q → Bool}
    (hc : ∀ H : Graph Q, H.Supp → (consB H = true ↔ M.cons H)) (T : Sel Q) :
    TieQ9 M (T.pick consB) := by
  refine ⟨fun X e id hX h => ?_, fun X e hX ⟨s, hs, hcs⟩ => ?_⟩
  · obtain ⟨s, hs, hcs, hid⟩ := T.pick_spec consB h
    exact ⟨s, hs, (hc _ (hX.add _ _ _ _)).mp hcs, hid⟩
  · exact T.pick_isSome consB ⟨s, hs, (hc _ (hX.add _ _ _ _)).mpr hcs⟩

/-- The classical decision of `M.cons` (proof level). -/
noncomputable def consC (M : Model Q) (H : Graph Q) : Bool :=
  @decide (M.cons H) (Classical.propDecidable _)

theorem consC_iff (M : Model Q) (H : Graph Q) : consC M H = true ↔ M.cons H := by
  unfold consC
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The proof-level tie-break of a selection for a model. -/
noncomputable def tieOf (M : Model Q) (T : Sel Q) : Tie Q := T.pick (consC M)

theorem tieQ9_tieOf (M : Model Q) (T : Sel Q) : TieQ9 M (tieOf M T) :=
  tieQ9_pick (fun H _ => consC_iff M H) T

theorem tieQ9_least (M : Model Q) : TieQ9 M (tieOf M .least) := tieQ9_tieOf M _
theorem tieQ9_greatest (M : Model Q) : TieQ9 M (tieOf M .greatest) := tieQ9_tieOf M _
theorem tieQ9_ctx (M : Model Q) : TieQ9 M (tieOf M .ctx) := tieQ9_tieOf M _

/-! ### `Model.sc`, for every selection -/

section SC

variable {P : Program Q} {n : ℕ}

/-- Soundness for `sc` (no hypothesis). -/
theorem sc_sound (T : Sel Q) {c : Config Q} (h : ReachX Model.sc (tieOf Model.sc T) P c)
    (hn : Model.sc.nextP P c.G = none) : Model.sc.Sem P c.G :=
  reported_mem_semX h hn

/-- Completeness for `sc`. -/
theorem sc_complete (T : Sel Q) (hb : P.Bounded n) {G : Graph Q} (hG : Model.sc.Sem P G) :
    ∃ c, ReachX Model.sc (tieOf Model.sc T) P c ∧ c.G = G ∧ Model.sc.nextP P c.G = none :=
  completeX (tieQ9_tieOf _ T) hb hG

/-- `reported_iff_sem` for `sc`. -/
theorem sc_reported_iff_sem (T : Sel Q) (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX Model.sc (tieOf Model.sc T) P c ∧ Model.sc.nextP P c.G = none ∧ c.G = G) ↔
      Model.sc.Sem P G :=
  reported_iff_semX (tieQ9_tieOf _ T) hb

/-- Optimality for `sc`. -/
theorem sc_optimality (T : Sel Q) (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c₁ c₂ : Config Q} (h₁ : StepSeq Model.sc (tieOf Model.sc T) P Config.init S₁ c₁)
    (h₂ : StepSeq Model.sc (tieOf Model.sc T) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityX (tieQ9_tieOf _ T) hb h₁ h₂ hG

/-! #### The three ties -/

theorem sc_least_sound {c : Config Q} (h : ReachX Model.sc (tieOf Model.sc .least) P c)
    (hn : Model.sc.nextP P c.G = none) : Model.sc.Sem P c.G := sc_sound _ h hn
theorem sc_least_complete (hb : P.Bounded n) {G : Graph Q} (hG : Model.sc.Sem P G) :
    ∃ c, ReachX Model.sc (tieOf Model.sc .least) P c ∧ c.G = G ∧
      Model.sc.nextP P c.G = none := sc_complete _ hb hG
theorem sc_least_reported_iff_sem (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX Model.sc (tieOf Model.sc .least) P c ∧ Model.sc.nextP P c.G = none ∧
      c.G = G) ↔ Model.sc.Sem P G := sc_reported_iff_sem _ hb
theorem sc_least_optimality (hb : P.Bounded n) {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : StepSeq Model.sc (tieOf Model.sc .least) P Config.init S₁ c₁)
    (h₂ : StepSeq Model.sc (tieOf Model.sc .least) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ := sc_optimality _ hb h₁ h₂ hG

theorem sc_greatest_sound {c : Config Q} (h : ReachX Model.sc (tieOf Model.sc .greatest) P c)
    (hn : Model.sc.nextP P c.G = none) : Model.sc.Sem P c.G := sc_sound _ h hn
theorem sc_greatest_complete (hb : P.Bounded n) {G : Graph Q} (hG : Model.sc.Sem P G) :
    ∃ c, ReachX Model.sc (tieOf Model.sc .greatest) P c ∧ c.G = G ∧
      Model.sc.nextP P c.G = none := sc_complete _ hb hG
theorem sc_greatest_reported_iff_sem (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX Model.sc (tieOf Model.sc .greatest) P c ∧ Model.sc.nextP P c.G = none ∧
      c.G = G) ↔ Model.sc.Sem P G := sc_reported_iff_sem _ hb
theorem sc_greatest_optimality (hb : P.Bounded n) {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : StepSeq Model.sc (tieOf Model.sc .greatest) P Config.init S₁ c₁)
    (h₂ : StepSeq Model.sc (tieOf Model.sc .greatest) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ := sc_optimality _ hb h₁ h₂ hG

theorem sc_ctx_sound {c : Config Q} (h : ReachX Model.sc (tieOf Model.sc .ctx) P c)
    (hn : Model.sc.nextP P c.G = none) : Model.sc.Sem P c.G := sc_sound _ h hn
theorem sc_ctx_complete (hb : P.Bounded n) {G : Graph Q} (hG : Model.sc.Sem P G) :
    ∃ c, ReachX Model.sc (tieOf Model.sc .ctx) P c ∧ c.G = G ∧
      Model.sc.nextP P c.G = none := sc_complete _ hb hG
theorem sc_ctx_reported_iff_sem (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX Model.sc (tieOf Model.sc .ctx) P c ∧ Model.sc.nextP P c.G = none ∧
      c.G = G) ↔ Model.sc.Sem P G := sc_reported_iff_sem _ hb
theorem sc_ctx_optimality (hb : P.Bounded n) {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : StepSeq Model.sc (tieOf Model.sc .ctx) P Config.init S₁ c₁)
    (h₂ : StepSeq Model.sc (tieOf Model.sc .ctx) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ := sc_optimality _ hb h₁ h₂ hG

end SC

end Mixed.Pf

#print axioms Mixed.Pf.tieQ9_pick
#print axioms Mixed.Pf.tieQ9_least
#print axioms Mixed.Pf.tieQ9_greatest
#print axioms Mixed.Pf.tieQ9_ctx
#print axioms Mixed.Pf.sc_least_sound
#print axioms Mixed.Pf.sc_least_complete
#print axioms Mixed.Pf.sc_least_reported_iff_sem
#print axioms Mixed.Pf.sc_least_optimality
#print axioms Mixed.Pf.sc_greatest_sound
#print axioms Mixed.Pf.sc_greatest_complete
#print axioms Mixed.Pf.sc_greatest_reported_iff_sem
#print axioms Mixed.Pf.sc_greatest_optimality
#print axioms Mixed.Pf.sc_ctx_sound
#print axioms Mixed.Pf.sc_ctx_complete
#print axioms Mixed.Pf.sc_ctx_reported_iff_sem
#print axioms Mixed.Pf.sc_ctx_optimality
