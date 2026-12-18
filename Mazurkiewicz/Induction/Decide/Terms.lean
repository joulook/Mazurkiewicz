import Mazurkiewicz.Induction.Decide.Reach

/-!
# Schedule terms, computed on `Config`s

`induction-popl`, `concepts.tex` sec:terms: def:signature, the value `valt` of a
schedule term, in an executable form; for plain programs under SC.

* `valtCfg P τ`: the value of the term `τ` computed on `Config`s, with the
  computed maximal step `stepC` (`Induction/BarCheck.lean`). A `Config` is the
  executable representation of a graph: it keeps the events, `rf`, `co` and
  the insertion order. It is NOT the paper's configuration (local states and
  memory), which is `Conf` (`Induction/States.lean`). The head of the
  list is the thread of the last step, as for `valt`.
* `valt_eq_valtCfg`: `valt P τ = (valtCfg P τ).map Config.abs`. `valt` is
  noncomputable (`apT` decides `ExecSC` classically); through this equation
  the values of concrete terms are evaluated in the kernel (`decide +kernel`),
  as in `Induction/RWExample.lean`.
* `exists_valt_of_valtCfg`: a decidable property of the graph of the computed
  configuration is a property of the value of the term.

What is restricted with respect to the paper. Nothing is claimed beyond
def:signature: `valtCfg` is an implementation of `valt`, not a paper item. As
for `valt`, a symbol outside `P.threads` has no value, and there are no choice
symbols; `Tid`, `Loc`, `Val` are `ℕ`. `valtCfg` is executable relative to
executable `P.step` and `P.mem`; the theorem does not establish that they are
computable. The proof keeps two invariants of the computed configuration: it is
well formed (`Config.Wf`) and its graph is in `Exec_SC(P)`; `mstep_of_stepC`
needs both.
-/

namespace Trust

open Program

/-- `valt` computed on `Config`s (graph representations, not the paper's
configurations): the `Config` of the value of a schedule term (head = last step), `none` when the term has no value. -/
def valtCfg (P : Program) : List Tid → Option Config
  | [] => some (Config.init P.mem)
  | t :: τ => (valtCfg P τ).bind (fun c => if t ∈ P.threads then stepC P c t else none)

/-- The invariant of `valtCfg` together with the equation, by induction on the
term. -/
private theorem valtCfg_inv (P : Program) (τ : List Tid) :
    valt P τ = (valtCfg P τ).map Config.abs ∧
      ∀ c, valtCfg P τ = some c → c.Wf ∧ ExecSC P c.abs := by
  induction τ with
  | nil =>
    refine ⟨?_, fun c hc => ?_⟩
    · change some (Graph.init P.mem) = some (Config.init P.mem).abs
      rw [Config.init_abs]
    · cases hc
      refine ⟨Config.init_wf _, ?_⟩
      rw [Config.init_abs]
      exact execSC_init P
  | cons t τ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases hτ : valtCfg P τ with
    | none =>
      rw [hτ] at ih1
      have hcfg : valtCfg P (t :: τ) = none := by
        change (Option.bind (valtCfg P τ) _) = none
        rw [hτ]
        rfl
      refine ⟨?_, fun c hc => ?_⟩
      · rw [valt_cons, ih1, hcfg]
        rfl
      · rw [hcfg] at hc
        cases hc
    | some c =>
      rw [hτ] at ih1
      obtain ⟨hW, hE⟩ := ih2 c hτ
      have hval : valt P (t :: τ) = apT P t c.abs := by
        rw [valt_cons, ih1]
        rfl
      have hcfg : valtCfg P (t :: τ) = if t ∈ P.threads then stepC P c t else none := by
        change (Option.bind (valtCfg P τ) _) = _
        rw [hτ]
        rfl
      rw [hval, hcfg]
      by_cases ht : t ∈ P.threads
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
        cases hs : stepC P c t with
        | some c' =>
          obtain ⟨hm, hW'⟩ := mstep_of_stepC hW hE ht hs
          exact ⟨apT_eq_some_iff.mpr hm, fun c'' hc'' => by
            cases hc''
            exact ⟨hW', hm.execSC_right⟩⟩
        | none =>
          refine ⟨?_, fun _ h => by cases h⟩
          cases ha : apT P t c.abs with
          | none => rfl
          | some G' =>
            obtain ⟨a, -, hstep, -⟩ := (apT_eq_some_iff.mp ha).new_event
            unfold stepC at hs
            rw [Config.trace_eq c hW, hstep] at hs
            cases hs
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
        refine ⟨?_, fun _ h => by cases h⟩
        cases ha : apT P t c.abs with
        | none => rfl
        | some G' =>
          obtain ⟨a, ht', -, -⟩ := (apT_eq_some_iff.mp ha).new_event
          exact absurd ht' ht

/-- `valt` is computed by `valtCfg`. -/
theorem valt_eq_valtCfg (P : Program) (τ : List Tid) :
    valt P τ = (valtCfg P τ).map Config.abs :=
  (valtCfg_inv P τ).1

/-- A configuration computed by `valtCfg` is well formed, and its graph is in
`Exec_SC(P)`. -/
theorem valtCfg_wf {P : Program} {τ : List Tid} {c : Config} (h : valtCfg P τ = some c) :
    c.Wf ∧ ExecSC P c.abs :=
  (valtCfg_inv P τ).2 c h

/-- A decidable property of the graph of the computed configuration holds of
the value of the term (the form in which concrete terms are evaluated by
`decide +kernel`). -/
theorem exists_valt_of_valtCfg {P : Program} {τ : List Tid} {p : Graph → Prop}
    [DecidablePred p] (h : (valtCfg P τ).map (fun c => decide (p c.abs)) = some true) :
    ∃ G, valt P τ = some G ∧ p G := by
  rw [valt_eq_valtCfg]
  cases hc : valtCfg P τ with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    exact ⟨c.abs, rfl, of_decide_eq_true (Option.some.inj h)⟩

end Trust
