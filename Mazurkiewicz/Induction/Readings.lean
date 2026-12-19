import Mazurkiewicz.Induction.Certificate
import Mazurkiewicz.Induction.TreeAutomata
import Mazurkiewicz.Induction.RWExample

/-!
# A certificate read as a tree automaton

`induction-popl`, `concepts.tex` sec:certificates: rem:readings (i)
(`concepts.tex:509–515`), with def:fta and the monadic case of def:trees
(`prelim.tex:442–472`, `Induction/TreeAutomata.lean`). Also the equation
`valt(τ) = ⟦τ⟧_{𝔾_P}` of def:signature (`concepts.tex:420–432`), which the
library otherwise states only in a docstring (`Induction/MaxStep.lean`).

Paper items covered.

* def:signature, `valt(τ) = ⟦τ⟧_{𝔾_P}`: `graphAlg`, `graphAlg_eval`.
* rem:readings (i), the automaton `𝒜`: `Certificate.automaton` (completion of
  `Certificate.toPDBUTA` with the non-final sink `none`), with
  `Certificate.automaton_run` (`⟦τ⟧_𝒜 = δ̂(τ)`),
  `Certificate.mem_automaton_lang` (`L(𝒜) = dom δ̂`),
  `Certificate.automaton_lang_recognizable` (def:fta, for finite `Q`) and
  `Certificate.automaton_toDFA_eval` (the same automaton as a Mathlib `DFA`).
* rem:readings (i), the two claims: `Certificate.valid_mem_automaton_lang`
  (`Valid_P ⊆ L(𝒜)`) and `Certificate.valt_mem_γ_automaton` /
  `Certificate.valt_mem_γSink` (`valt(τ) ∈ γ(⟦τ⟧_𝒜)`), both from
  thm:soundness (`Certificate.run_valt`).

How the text is read here (differences from the paper).

* D9 (infinite alphabet). `SigP` is `monadic Tid` with `Tid = ℕ`: a
  generalisation of the paper's finite `Σ_P` (`Tid = {1..k}`, `C_P` finite).
  Symbols `t ∉ P.threads` have no value in `𝔾_P` (`apT`), but `𝒜` reads them,
  through `δ(q, t)`, which the certificate may define. The hypothesis
  `[Finite Q]` makes the set of states finite, but it does not make `𝒜` the
  paper's finite-alphabet instance: the alphabet stays infinite.
* D10 (no choice symbols). `Σ_P = {ι} ∪ Tid × C_P` is `{ι} ∪ Tid` (`ι = none`,
  `(t,∗) = some t`), as for `Certificate` and `valt` (`C_P = {∗}`).
* D11 (finiteness of `Q`). `Certificate P Q` allows any type `Q`. The
  statements on `𝒜` do not need finiteness; it enters only in
  `Certificate.automaton_lang_recognizable [Finite Q]`. The state type of `𝒜`
  is `Option Q`.
* D12 ("final states are the elements of `Q`"). `F = some '' univ`, i.e. every
  state but the sink. With this reading `L(𝒜) = dom δ̂`
  (`Certificate.mem_automaton_lang`), which the remark does not state.
* D13. `Valid_P ⊆ L(𝒜)` is in general strict; the remark does not claim
  otherwise. The only example here (`RW.certRW_lang_not_subset_valid`, last
  section) lies outside the paper's alphabet: its symbol `2` is not a thread of
  `P^rw`, and over the threads of `P^rw` every term is valid (`RW.rw_valid`).
  Strictness within the paper's setting (e.g. a step of a terminated thread) is
  not formalised.
* D14 (`valt(τ) ∈ γ(⟦τ⟧_𝒜)`). `γ` is defined on `Q` only; for `τ ∈ Valid_P`,
  `⟦τ⟧_𝒜` is a state of `Q`, not the sink. Stated as an existential over the
  state, and with `γ` extended by `∅` at the sink (`Certificate.γSink`).

Conventions.

* As in `Induction/MaxStep.lean` and `Induction/TreeAutomata.lean` (D8): the
  head of a list `τ : List Tid` is the root of `Term.ofList τ`, i.e. the last
  step. The paper's string of `τ` is `τ.reverse`, and `DFA.eval τ.reverse`
  reads the term from the leaf.
-/

namespace Trust

open Program TA

variable {P : Program} {Q : Type}

/-- `Σ_P` of def:signature with `C_P = {∗}`: `ι = none`, `(t,∗) = some t`
(D9, D10). -/
abbrev SigP : RankedAlphabet := monadic Tid

/-- The graph algebra `𝔾_P` (def:signature) as a partial `Σ_P`-algebra. -/
noncomputable def graphAlg (P : Program) : PAlgebra SigP Graph where
  op f v := match f, v with
    | none, _ => some (Graph.init P.mem)
    | some t, v => apT P t (v ⟨0, Nat.one_pos⟩)

/-- `valt(τ) = ⟦τ⟧_{𝔾_P}` (def:signature): `valt` is the value in `graphAlg`. -/
theorem graphAlg_eval (P : Program) (τ : List Tid) :
    (graphAlg P).eval (Term.ofList τ) = valt P τ := by
  induction τ with
  | nil => rw [PAlgebra.eval_ofList_nil]; rfl
  | cons t τ ih => rw [PAlgebra.eval_ofList_cons, ih]; rfl

namespace Certificate

/-- `(Q, q₀, δ)` as a partial deterministic bottom-up automaton over `Σ_P`,
all states final. -/
def toPDBUTA (C : Certificate P Q) : PDBUTA SigP Q where
  alg := ⟨fun f v => match f, v with
    | none, _ => some C.q₀
    | some t, v => C.δ (v ⟨0, Nat.one_pos⟩) t⟩
  final := Set.univ

/-- rem:readings (i): the automaton `𝒜`, the completion of `δ` with the
non-final sink `none`; its final states are `some '' Q` (D12). -/
def automaton (C : Certificate P Q) : DBUTA SigP (Option Q) :=
  C.toPDBUTA.complete

theorem prun_ofList (C : Certificate P Q) (τ : List Tid) :
    C.toPDBUTA.prun (Term.ofList τ) = C.run τ := by
  induction τ with
  | nil => exact (PAlgebra.eval_ofList_nil _).trans rfl
  | cons t τ ih =>
    refine (PAlgebra.eval_ofList_cons _ t τ).trans ?_
    change (C.toPDBUTA.prun (Term.ofList τ)).bind _ = _
    rw [ih]
    rfl

/-- rem:readings (i), state reached: `⟦τ⟧_𝒜 = δ̂(τ)`, the sink exactly when
`δ̂(τ)` is undefined. -/
theorem automaton_run (C : Certificate P Q) (τ : List Tid) :
    C.automaton.run (Term.ofList τ) = C.run τ :=
  (C.toPDBUTA.complete_run _).trans (C.prun_ofList τ)

/-- rem:readings (i), acceptance: `L(𝒜) = dom δ̂` (D12). -/
theorem mem_automaton_lang (C : Certificate P Q) (τ : List Tid) :
    Term.ofList τ ∈ C.automaton.lang ↔ (C.run τ).isSome := by
  change Term.ofList τ ∈ C.toPDBUTA.complete.lang ↔ _
  rw [PDBUTA.mem_complete_lang, prun_ofList]
  cases C.run τ <;> simp [toPDBUTA]

/-- rem:readings (i) with def:fta: `L(𝒜)` is recognizable when `Q` is finite
(D9: over the infinite alphabet `SigP`). -/
theorem automaton_lang_recognizable [Finite Q] (C : Certificate P Q) :
    Recognizable C.automaton.lang :=
  ⟨Option Q, inferInstance, C.automaton, rfl⟩

/-- rem:readings (i), first claim: `Valid_P ⊆ L(𝒜)` (by thm:soundness). -/
theorem valid_mem_automaton_lang (C : Certificate P Q) {τ : List Tid}
    (h : Valid P τ) : Term.ofList τ ∈ C.automaton.lang := by
  obtain ⟨G, hG⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨q, hq, -⟩ := C.run_valt hG
  rw [mem_automaton_lang, hq]
  rfl

/-- `γ` extended to the sink by `∅` (D14). -/
def γSink (C : Certificate P Q) : Option Q → Set Graph
  | none => ∅
  | some q => C.γ q

/-- rem:readings (i), second claim: `valt(τ) ∈ γ(⟦τ⟧_𝒜)` for `τ ∈ Valid_P`;
`⟦τ⟧_𝒜` is then a state of `Q`, not the sink (D14). -/
theorem valt_mem_γ_automaton (C : Certificate P Q) {τ : List Tid}
    {G : Graph} (h : valt P τ = some G) :
    ∃ q, C.automaton.run (Term.ofList τ) = some q ∧ G ∈ C.γ q := by
  obtain ⟨q, hq, hG⟩ := C.run_valt h
  exact ⟨q, by rw [automaton_run, hq], hG⟩

/-- The same, with `γ` extended by `∅` at the sink (D14). -/
theorem valt_mem_γSink (C : Certificate P Q) {τ : List Tid} {G : Graph}
    (h : valt P τ = some G) : G ∈ C.γSink (C.automaton.run (Term.ofList τ)) := by
  obtain ⟨q, hq, hG⟩ := C.valt_mem_γ_automaton h
  rw [hq]
  exact hG

/-- Word reading: `𝒜` as a Mathlib `DFA` over `Tid`, reading the term from
the leaf (`τ.reverse` = execution order, D8). -/
theorem automaton_toDFA_eval (C : Certificate P Q) (τ : List Tid) :
    C.automaton.toDFA.eval τ.reverse = C.run τ := by
  rw [← DBUTA.run_ofList, automaton_run]

end Certificate

/-! ### An example outside the paper's alphabet (D13)

The term `[2]` uses the symbol `2`, which is not a thread of `P^rw`
(`Mono.rw.threads = [0, 1]`), so it lies outside the paper's `Σ_P`. The
one-state certificate `certRW` accepts it, and it is not valid. This does not
show that `Valid_P ⊆ L(𝒜)` is strict within the paper's setting: over the
threads of `P^rw` every term is valid (`RW.rw_valid`). -/

/-- A term outside the paper's alphabet accepted by `𝒜` for `certRW` and not
valid (D9, D13). -/
theorem RW.certRW_lang_not_subset_valid :
    Term.ofList [2] ∈ RW.certRW.automaton.lang ∧ ¬ Valid Mono.rw [2] := by
  refine ⟨(Certificate.mem_automaton_lang _ _).mpr rfl, ?_⟩
  simp [Valid, valt, apT, Mono.rw]

end Trust
