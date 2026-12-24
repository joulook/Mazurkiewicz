import Mazurkiewicz.Mixed.Proof.Sched
import Mazurkiewicz.Mixed.Proof.ExploreX

/-!
# Mixed: the search for every scheduler

For a scheduler of the class `Sched` (an available event, none iff full; no thread order):

* For every `ModelX`, exclusive accesses included and without the mate rule:
  `Sched.sound` (the invariant), `Sched.reported_mem_semE` (a terminal configuration has a
  graph of the semantics), `Sched.optimality` (two runs that end in the same graph are equal),
  `Sched.eq_of_abs_eq`, `Sched.reach_finite`, `Sched.wf` (termination), `Sched.searchR` (the
  facts the depth-first search uses). Uniqueness is `optimalityN` with the trivial invariant.
* For a `Model` (with the write clause): `Sched.complete` (every graph of the semantics is the
  graph of a terminal reached configuration), `Sched.reported_iff_sem`, and
  `Sched.reported_eq`: two schedulers of the class report the same graphs. Completeness is
  `prodSeq_existsN` with the trivial invariant; the deferral targets are consistent for every
  scheduler (`deferCons_any`, the argument of `Model.deferCons`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Every `ModelX` -/

section AnyModel

variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}

/-- The trivial invariant is preserved by the steps of every search. -/
theorem jPres_true : JPres M tie P next (fun _ => True) := fun _ _ _ _ _ => trivial

/-- **Soundness**: every reached configuration satisfies the invariant: its graph is a
consistent, well-formed execution of `P`. -/
theorem Sched.sound (hS : Sched M P next) {c : Config Q} (h : ReachN M tie next c) :
    c.InvE M P :=
  ReachN.invE hS.schedSel h

/-- A reached configuration without a next event has a graph in the semantics. -/
theorem Sched.reported_mem_semE (hS : Sched M P next) {c : Config Q} (h : ReachN M tie next c)
    (hn : next c.G = none) : M.SemE P c.G := by
  have hc := hS.sound h
  exact ⟨hc.wf, hc.exec, hc.cons, (hS.none_iff _).mp hn⟩

/-- **Optimality**: two sequences of steps from the initial configuration that end in
configurations with the same graph are equal, and so are their ends. -/
theorem Sched.optimality (hS : Sched M P next) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n)
    {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : StepSeqN M tie next Config.init S₁ c₁) (h₂ : StepSeqN M tie next Config.init S₂ c₂)
    (hG : c₁.G = c₂.G) : S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityN hS.schedSel jPres_true hT hb trivial h₁ h₂ hG

/-- Reached configurations with the same graph are equal. -/
theorem Sched.eq_of_abs_eq (hS : Sched M P next) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n)
    {c₁ c₂ : Config Q} (h₁ : ReachN M tie next c₁) (h₂ : ReachN M tie next c₂)
    (hG : c₁.G = c₂.G) : c₁ = c₂ := by
  obtain ⟨S₁, hS₁⟩ := StepSeqN.of_reflTransGen h₁
  obtain ⟨S₂, hS₂⟩ := StepSeqN.of_reflTransGen h₂
  exact (hS.optimality hT hb hS₁ hS₂ hG).2

/-- A bounded program has finitely many reached configurations. -/
theorem Sched.reach_finite (hS : Sched M P next) {n : ℕ} (hb : P.Bounded n) :
    {c : Config Q | ReachN M tie next c}.Finite :=
  reachN_finite hS.schedSel hb

/-- **Termination**: the converse of the step is well-founded on the reached configurations. -/
theorem Sched.wf (hS : Sched M P next) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachN M tie next c} => StepN M tie next a.1 b.1) :=
  stepN_wf hS.schedSel hT hb

/-- `SearchR` for every scheduler: terminal configurations have no step, no step leads back,
and the descendants of two different successors are disjoint. -/
theorem Sched.searchR (hS : Sched M P next) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) :
    SearchR (StepN M tie next) (fun c => next c.G = none) where
  stuck _ _ _ hn hs := by
    have h := (stepN_iff_branch.mp hs).choose_spec.next
    rw [hn] at h
    cases h
  not_back _ _ hc hs hdc :=
    StepN.transGen_irrefl hS.schedSel hT (ReachN.invE hS.schedSel hc) (TransGen.head' hs hdc)
  disj _ _ _ _ hc h₁ h₂ hx₁ hx₂ := by
    obtain ⟨S, hS'⟩ := StepSeqN.of_reflTransGen hc
    obtain ⟨S₁, hS₁⟩ := StepSeqN.of_reflTransGen hx₁
    obtain ⟨S₂, hS₂⟩ := StepSeqN.of_reflTransGen hx₂
    have h := (hS.optimality hT hb (hS'.append (.cons h₁ hS₁)) (hS'.append (.cons h₂ hS₂)) rfl).1
    exact (List.cons.inj (List.append_cancel_left h)).1

end AnyModel

/-! ### Models with the write clause: completeness -/

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}

/-- The deferral targets are consistent for every scheduler (`Model.deferCons`). -/
theorem deferCons_any (hT : TieQ9 M tie) : DeferCons M.toModelX tie P next (fun _ => True) :=
  fun hx _ _ _ _ hY => (Replay.pfx hT hx.gp_right.cons hx.gp_right.exec hY).cons'

/-- A reached configuration without a next event has a graph in the semantics. -/
theorem Sched.reported_mem_sem (hS : Sched M.toModelX P next) {c : Config Q}
    (h : ReachN M.toModelX tie next c) (hn : next c.G = none) : M.Sem P c.G :=
  hS.reported_mem_semE h hn

/-- **Completeness**: for a bounded program, every graph of the semantics is the graph of a
reached configuration without next event. -/
theorem Sched.complete (hS : Sched M.toModelX P next) (hT : TieQ9 M tie) {n : ℕ}
    (hb : P.Bounded n) {G : Graph Q} (hG : M.Sem P G) :
    ∃ c, ReachN M.toModelX tie next c ∧ c.G = G ∧ next c.G = none := by
  obtain ⟨-, hE, hc, hf⟩ := hG
  obtain ⟨S, c', -, h2, h3⟩ := prodSeq_existsN hS.schedSel jPres_true (deferCons_any hT) hT hb
    hf _ Config.init rfl Config.inv_init trivial
    (Pfx.of_isPrefixOf hc hE (Graph.empty_isPrefixOf G))
  refine ⟨c', h2.reachN .refl, h3, ?_⟩
  rw [h3]
  exact (hS.none_iff G).mpr hf

/-- Soundness and completeness together: the reported graphs are the semantics. -/
theorem Sched.reported_iff_sem (hS : Sched M.toModelX P next) (hT : TieQ9 M tie) {n : ℕ}
    (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachN M.toModelX tie next c ∧ next c.G = none ∧ c.G = G) ↔ M.Sem P G := by
  constructor
  · rintro ⟨c, h1, h2, rfl⟩
    exact hS.reported_mem_sem h1 h2
  · intro h
    obtain ⟨c, h1, h2, h3⟩ := hS.complete hT hb h
    exact ⟨c, h1, h3, h2⟩

/-- Two schedulers of the class report the same graphs. -/
theorem Sched.reported_eq {next' : Graph Q → Option (Ev Q)} (hS : Sched M.toModelX P next)
    (hS' : Sched M.toModelX P next') (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n)
    {G : Graph Q} :
    (∃ c, ReachN M.toModelX tie next c ∧ next c.G = none ∧ c.G = G) ↔
      (∃ c, ReachN M.toModelX tie next' c ∧ next' c.G = none ∧ c.G = G) :=
  (hS.reported_iff_sem hT hb).trans (hS'.reported_iff_sem hT hb).symm

end Model

end Mixed.Pf
