import Mazurkiewicz.Mixed.Proof.SchedSearch

/-!
# Mixed: schedulers that read the run

A scheduler may read the whole run so far: `σ : List (Config Q) → Option (Ev Q)` is applied to
the list of configurations from the initial one to the current one. `RunH M tie σ L`: `L` is such
a run (it starts at `Config.init`, and each configuration is followed by a step of `StepN` for
the event `σ` chooses on the run up to it). `SchedH`: `σ` picks an available event of the
current graph, none iff it is full.

`AgreeH`: any two runs that end in configurations with the same graph make the same choice.
Under `AgreeH` the run-dependent scheduler is a graph scheduler in disguise: `nextOfH` (the choice
of any run that ends in the graph, `nextP` on graphs that no run reaches) is of the class `Sched`
(`SchedH.sched`), every run is a sequence of its steps (`RunH.stepSeqN`) and every configuration
it reaches ends a run (`ReachN.runH`). So the results for graph schedulers transfer:
`SchedH.sound`, `SchedH.reported_mem_semE`, `SchedH.complete`, `SchedH.optimality` (two runs that
end in the same graph are equal).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-- The runs of the search for a scheduler that reads the run. -/
inductive RunH (M : ModelX Q) (tie : Tie Q) (σ : List (Config Q) → Option (Ev Q)) :
    List (Config Q) → Prop
  | init : RunH M tie σ [Config.init]
  | step {h : List (Config Q)} {c d : Config Q} :
      RunH M tie σ (h ++ [c]) → StepN M tie (fun _ => σ (h ++ [c])) c d →
      RunH M tie σ (h ++ [c, d])

/-- A run-dependent scheduler picks an available event of the current graph, none iff it is
full. -/
structure SchedH (M : ModelX Q) (P : Program Q) (σ : List (Config Q) → Option (Ev Q)) :
    Prop where
  /-- the chosen event is available -/
  avail : ∀ h c e, σ (h ++ [c]) = some e → e ∈ M.availM P c.G
  /-- no event is chosen iff the graph is full -/
  none_iff : ∀ h c, σ (h ++ [c]) = none ↔ M.FullM P c.G

/-- Two runs that end in configurations with the same graph make the same choice. -/
def AgreeH (M : ModelX Q) (tie : Tie Q) (σ : List (Config Q) → Option (Ev Q)) : Prop :=
  ∀ h₁ c₁ h₂ c₂, RunH M tie σ (h₁ ++ [c₁]) → RunH M tie σ (h₂ ++ [c₂]) → c₁.G = c₂.G →
    σ (h₁ ++ [c₁]) = σ (h₂ ++ [c₂])

open Classical in
/-- The graph scheduler of a run-dependent one: the choice of some run that ends in the graph,
`nextP` on the graphs that no run reaches. -/
noncomputable def nextOfH (M : ModelX Q) (tie : Tie Q) (P : Program Q)
    (σ : List (Config Q) → Option (Ev Q)) (G : Graph Q) : Option (Ev Q) :=
  if h : ∃ L : List (Config Q) × Config Q, RunH M tie σ (L.1 ++ [L.2]) ∧ L.2.G = G then
    σ (h.choose.1 ++ [h.choose.2])
  else M.nextP P G

variable {M : ModelX Q} {tie : Tie Q} {P : Program Q} {σ : List (Config Q) → Option (Ev Q)}

/-- On the graph of a run, `nextOfH` is the choice of that run. -/
theorem nextOfH_eq (hA : AgreeH M tie σ) {h : List (Config Q)} {c : Config Q}
    (hr : RunH M tie σ (h ++ [c])) : nextOfH M tie P σ c.G = σ (h ++ [c]) := by
  have hex : ∃ L : List (Config Q) × Config Q, RunH M tie σ (L.1 ++ [L.2]) ∧ L.2.G = c.G :=
    ⟨(h, c), hr, rfl⟩
  unfold nextOfH
  split
  · next h' => exact hA _ _ _ _ h'.choose_spec.1 hr h'.choose_spec.2
  · exact absurd hex ‹_›

/-- `nextOfH` is a scheduler. -/
theorem SchedH.sched (hS : SchedH M P σ) : Sched M P (nextOfH M tie P σ) where
  avail G e he := by
    unfold nextOfH at he
    split at he
    · next hex =>
      have := hS.avail _ _ e he
      rwa [hex.choose_spec.2] at this
    · exact ModelX.mem_availM_of_nextP he
  none_iff G := by
    unfold nextOfH
    split
    · next hex =>
      rw [hS.none_iff, hex.choose_spec.2]
    · exact ModelX.nextP_eq_none_iff

/-- A step for the constant scheduler with the value of `next` at the source is a step for
`next`. -/
theorem StepN.of_const {n : Option (Ev Q)} {next : Graph Q → Option (Ev Q)} {c d : Config Q}
    (h : StepN M tie (fun _ => n) c d) (hn : next c.G = n) : StepN M tie next c d := by
  subst hn
  cases h with
  | nr h => exact .nr h
  | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
  | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
  | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5

/-- A step for `next` is a step for the constant scheduler with its value at the source. -/
theorem StepN.to_const {next : Graph Q → Option (Ev Q)} {c d : Config Q}
    (h : StepN M tie next c d) : StepN M tie (fun _ => next c.G) c d := by
  cases h with
  | nr h => exact .nr h
  | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
  | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
  | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5

/-- A run starts at the initial configuration and is a sequence of steps of `nextOfH`. -/
theorem RunH.stepSeqN (hA : AgreeH M tie σ) {L : List (Config Q)} (hr : RunH M tie σ L) :
    ∃ S c, L = Config.init :: S ∧ L.getLast? = some c ∧
      StepSeqN M tie (nextOfH M tie P σ) Config.init S c := by
  induction hr with
  | init => exact ⟨[], Config.init, rfl, rfl, .nil _⟩
  | @step h c d hr hs ih =>
    obtain ⟨S, c', hL, hl, hS⟩ := ih
    have hc' : c' = c := by
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
      exact (Option.some.inj hl).symm
    rw [hc'] at hS
    refine ⟨S ++ [d], d, ?_, by simp, hS.append (.single (hs.of_const (nextOfH_eq hA hr)))⟩
    rw [show h ++ [c, d] = (h ++ [c]) ++ [d] by simp, hL]
    simp

/-- A configuration reached by `nextOfH` ends a run. -/
theorem ReachN.runH (hA : AgreeH M tie σ) {c : Config Q}
    (h : ReachN M tie (nextOfH M tie P σ) c) : ∃ L, RunH M tie σ (L ++ [c]) := by
  induction h with
  | refl => exact ⟨[], RunH.init⟩
  | @tail b d _ hs ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L ++ [b], ?_⟩
    have h2 := hs.to_const
    rw [nextOfH_eq hA hL] at h2
    have := RunH.step hL h2
    simpa using this

/-- The last configuration of a run is reached by `nextOfH`. -/
theorem RunH.reachN (hA : AgreeH M tie σ) {h : List (Config Q)} {c : Config Q}
    (hr : RunH M tie σ (h ++ [c])) : ReachN M tie (nextOfH M tie P σ) c := by
  obtain ⟨S, c', -, hl, hS⟩ := hr.stepSeqN (P := P) hA
  have hc' : c' = c := by
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
    exact (Option.some.inj hl).symm
  rw [hc'] at hS
  exact hS.reachN .refl

/-- **Soundness** for a run-dependent scheduler with agreement. -/
theorem SchedH.sound (hS : SchedH M P σ) (hA : AgreeH M tie σ) {h : List (Config Q)}
    {c : Config Q} (hr : RunH M tie σ (h ++ [c])) : c.InvE M P :=
  (hS.sched (tie := tie)).sound (hr.reachN hA)

/-- The end of a run without next event has a graph in the semantics. -/
theorem SchedH.reported_mem_semE (hS : SchedH M P σ) (hA : AgreeH M tie σ) {h : List (Config Q)}
    {c : Config Q} (hr : RunH M tie σ (h ++ [c])) (hn : σ (h ++ [c]) = none) :
    M.SemE P c.G :=
  (hS.sched (tie := tie)).reported_mem_semE (hr.reachN hA)
    ((nextOfH_eq hA hr).trans hn)

/-- **Optimality** for a run-dependent scheduler with agreement: two runs that end in
configurations with the same graph are equal. -/
theorem SchedH.optimality (hS : SchedH M P σ) (hA : AgreeH M tie σ) (hT : TieQ9E M tie) {n : ℕ}
    (hb : P.Bounded n) {L₁ L₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (r₁ : RunH M tie σ L₁) (r₂ : RunH M tie σ L₂) (h₁ : L₁.getLast? = some c₁)
    (h₂ : L₂.getLast? = some c₂) (hG : c₁.G = c₂.G) : L₁ = L₂ := by
  obtain ⟨S₁, d₁, rfl, hl₁, hS₁⟩ := r₁.stepSeqN (P := P) hA
  obtain ⟨S₂, d₂, rfl, hl₂, hS₂⟩ := r₂.stepSeqN (P := P) hA
  rw [h₁] at hl₁
  rw [h₂] at hl₂
  cases hl₁
  cases hl₂
  rw [((hS.sched (tie := tie)).optimality hT hb hS₁ hS₂ hG).1]

end Mixed.Pf

namespace Mixed.Pf

variable {Q : Type} [DecidableEq Q] [Membership Val Q] {M : Model Q} {tie : Tie Q}
  {P : Program Q} {σ : List (Config Q) → Option (Ev Q)}

/-- **Completeness** for a run-dependent scheduler with agreement: every graph of the semantics
ends a run without next event. -/
theorem SchedH.complete (hS : SchedH M.toModelX P σ) (hA : AgreeH M.toModelX tie σ)
    (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {G : Graph Q} (hG : M.Sem P G) :
    ∃ h c, RunH M.toModelX tie σ (h ++ [c]) ∧ c.G = G ∧ σ (h ++ [c]) = none := by
  obtain ⟨c, hc, hcG, hn⟩ := (hS.sched (tie := tie)).complete hT hb hG
  obtain ⟨L, hL⟩ := hc.runH hA
  exact ⟨L, c, hL, hcG, (nextOfH_eq hA hL).symm.trans hn⟩

end Mixed.Pf
