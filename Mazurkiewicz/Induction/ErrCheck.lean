import Mazurkiewicz.Induction.ErrProp
import Mazurkiewicz.Induction.Decide.ErrDecide

/-!
# `Check` with its tests on graphs with error events: definitions

`induction-popl`, `dpor.tex`, the paragraph after cor:errenc (lines 678-695),
with def:enumerator and cor:enum (sec:enum). This file has the definitions;
soundness (cor:enum (1)) is `checkE_sound_of_complete` and `checkE_sound` in
`ErrCheckSound.lean`, through the transfer lemmas of `ErrCheckTransfer.lean`.

How the text is read here.

* Reading of the paragraph (R1). `CheckE` runs on the simple program `Q`
  itself: its enumerator lists graphs with error events (an `SEnumerator`),
  for cor:errenc the decoded lists `Ψ⁻¹` of `Enum₁(Q̂')` (`encEnum`), and the
  tests (`f`, `abad`) are evaluated on these decoded graphs, as
  dpor.tex:678-695 says ("the tests of `Check` are made on the graphs with
  error events"). `check_sound_err` of `ErrEnc.lean` (tests on the encoded
  graphs of `Q̂`, property `BadMark`) is a related reduction, not the checker
  of that paragraph.
* `SProgram.residual`, `SProgram.trunc`: def:residual and def:budget for
  simple programs; the encoding commutes with both
  (`SProgram.enc_residual_trunc`).
* `EGraph.init`, `EGraph.size` (the error events are counted, as in the
  paper's `|F|`), `EGraph.comp`. `EGraph.comp` unions the sets of erred
  threads. It is the paper's composition `E ⊙ F` (def:compose) only on
  compatible pairs: `F` an execution of the residual program of an execution
  `E`, so that a thread that has erred in `E` has no event in `F` (its
  residual has no action, `SProgram.stop`). On other pairs (an erred thread of
  `E` with events in `F`) the definition moves the error after those events,
  which is not a concatenation; no statement here uses it there.
* `SAbstraction`: def:abstraction on graphs with error events, with the
  configuration given by representatives `u b t` and a memory `μ b`.
* `SEnumerator` with `CompleteOn`, `SoundOn`, `OptimalOn` on a class `C` of
  simple programs; `encEnum m exploreC` has the three on `NoMark m`.
* `CheckE`, `checkItemsE`, `checkOKE`: the same shape as `Check`; executable
  relative to executable supplied functions. `checkE_fst`, `checkE_count`
  describe its two outputs.

Differences from the paper (for this file and the two that build on it).

* Simple programs only (read, write, error; no `ndet`, no `block`).
* Executions with error events are the consistent executions `ExecESC`, not
  the step-reachable graphs (no step relation on `EGraph`; prop:reach-exec).
* Soundness assumes `NoMark m`: `Q` does not read or write a marker. This is
  the hypothesis of the paragraph ("`P` simple and does not use `λ_t`"), not
  one of cor:enum; for `checkE_sound_of_complete` (any enumerator) it is a
  hypothesis stronger than the paper's cor:enum (1). With the infinite marker
  range below it is also stronger than the paragraph's condition for finitely
  many threads: a bounded program that reads every location (read `0`, then
  read the value read) satisfies `NoMark m` for no `m`.
* Only `Bad_err` (`BadErr`); cor:enum allows any extension-closed `Bad`.
* Only cor:enum (1); (2) and (3) are not stated for `CheckE` (the relation of
  the counts to `Check` on `Q̂` is `checkE_count_encEnum`).
* `Loc = Val = ℕ`, `Tid = ℕ`.
* As in `Check.lean`: an enumerator takes the bound `n` as an argument; `B` is
  a list (repetitions allowed); `Abad` is a Boolean function; "terminates"
  is totality of the function. The explorer of the instance `checkE_sound`
  is the verified `exploreC` of the port, in place of the paper's ass:trust.
* The markers are an infinite injective range `m.lam : Tid → Loc`, also for
  identifiers that are not threads; the paper reserves `λ_t` for finitely
  many threads.
* `SProgram.stop` forbids only the immediate `none` continuation after an
  error; the paper forbids every continuation and asks prefix-closed domains.
* The graphs with error events have trailing errors only (`EGraph`,
  `DTail`/`DHatTail`), not all of the paper's `D`/`D̂`.
* Executability is relative to executable supplied functions (`Q.step`,
  `Q.mem`, the markers, `u`, `μ`, `f`, `abad`, the enumerator); `SEnumerator` alone does
  not formalise "effectively given".
-/

namespace Trust

open Program

/-! ### Residual and truncated simple programs -/

/-- The residual program `Q_{s,μ}` of a simple program (def:residual). -/
def SProgram.residual (Q : SProgram) (u : Tid → List (Option Val)) (μ : Loc → Val) :
    SProgram where
  threads := Q.threads
  threads_nodup := Q.threads_nodup
  step := fun t x => if t ∈ Q.threads then Q.step t (u t ++ x) else none
  mem := μ
  step_none := by intro t ht; simp [ht]
  stop := by
    intro t x h
    by_cases ht : t ∈ Q.threads
    · simp only [ht, ite_true] at h ⊢
      rw [← List.append_assoc]
      exact Q.stop _ _ h
    · simp [ht] at h

/-- The truncation `Q|κ` of a simple program (def:budget). -/
def SProgram.trunc (Q : SProgram) (κ : Tid → ℕ) : SProgram where
  threads := Q.threads
  threads_nodup := Q.threads_nodup
  step := fun t u => if u.length < κ t then Q.step t u else none
  mem := Q.mem
  step_none := by
    intro t ht
    split
    · exact Q.step_none t ht
    · rfl
  stop := by
    intro t u h
    split
    · next hlt =>
      have hlt' : u.length < κ t := by
        by_contra hn; simp [hn] at h
      simp only [hlt', ite_true] at h
      exact Q.stop _ _ h
    · rfl

theorem SProgram.trunc_bounded (Q : SProgram) {κ : Tid → ℕ} {K : ℕ} (h : ∀ t, κ t ≤ K) :
    (Q.trunc κ).Bounded K := by
  intro t u hu
  have hn : ¬ u.length < κ t := by have := h t; omega
  change (if u.length < κ t then Q.step t u else none) = none
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]

theorem SProgram.trunc_step_eq_some {Q : SProgram} {κ : Tid → ℕ} {t : Tid}
    {u : List (Option Val)} {a : SAct} (h : (Q.trunc κ).step t u = some a) :
    Q.step t u = some a := by
  change (if u.length < κ t then Q.step t u else none) = some a at h
  split at h
  · exact h
  · cases h

/-- An execution of a truncation is an execution of the program. -/
theorem SProgram.ExecESC.of_trunc {Q : SProgram} {κ : Tid → ℕ} {E : EGraph}
    (h : (Q.trunc κ).ExecESC E) : Q.ExecESC E :=
  ⟨h.1, ⟨h.2.1.1, fun e he => SProgram.trunc_step_eq_some (h.2.1.2.1 e he),
    fun t ht => SProgram.trunc_step_eq_some (h.2.1.2.2 t ht)⟩, h.2.2⟩

/-- lem:residual (2) for simple programs: the residual program depends on the
representatives only through their futures. -/
theorem SProgram.residual_eq_of {Q : SProgram} {u u' : Tid → List (Option Val)}
    {μ : Loc → Val} (h : ∀ t ∈ Q.threads, ∀ x, Q.step t (u t ++ x) = Q.step t (u' t ++ x)) :
    Q.residual u μ = Q.residual u' μ := by
  have hstep : (fun t x => if t ∈ Q.threads then Q.step t (u t ++ x) else none) =
      (fun t x => if t ∈ Q.threads then Q.step t (u' t ++ x) else none) := by
    funext t x
    by_cases ht : t ∈ Q.threads
    · simp only [ht, ↓reduceIte]
      exact h t ht x
    · simp only [ht, ↓reduceIte]
  unfold SProgram.residual
  simp only [hstep]

variable (m : Markers) {Q : SProgram}

/-- The encoding commutes with residuals and truncations. -/
theorem SProgram.enc_residual_trunc (Q : SProgram) (u : Tid → List (Option Val))
    (μ : Loc → Val) (κ : Tid → ℕ) :
    ((Q.residual u μ).trunc κ).enc m = ((Q.enc m).residual u μ).trunc κ := by
  unfold SProgram.enc SProgram.trunc SProgram.residual Program.trunc Program.residual
  simp only [Program.mk.injEq, true_and, and_true]
  funext t x
  by_cases h1 : x.length < κ t <;> by_cases h2 : t ∈ Q.threads <;> simp [h1, h2]

theorem SProgram.NoMark.residual_trunc (hQ : Q.NoMark m) (u : Tid → List (Option Val))
    (μ : Loc → Val) (κ : Tid → ℕ) : ((Q.residual u μ).trunc κ).NoMark m := by
  intro t x
  constructor
  · intro y h
    change (if x.length < κ t then
      (if t ∈ Q.threads then Q.step t (u t ++ x) else none) else none) = _ at h
    split at h
    · split at h
      · exact (hQ t _).1 y h
      · cases h
    · cases h
  · intro y v h
    change (if x.length < κ t then
      (if t ∈ Q.threads then Q.step t (u t ++ x) else none) else none) = _ at h
    split at h
    · split at h
      · exact (hQ t _).2 y v h
      · cases h
    · cases h

/-! ### Graphs with error events: initial graph, size, composition -/

/-- `G_init` as a graph with error events. -/
def EGraph.init (μ : Loc → Val) : EGraph := ⟨Graph.init μ, ∅⟩

/-- `|E|`: the events of the plain graph, the initialization event, and the
error events. -/
def EGraph.size (E : EGraph) : ℕ := E.G.size + E.errs.card

/-- The composition `E ⊙ F` (def:compose) on graphs with error events: the
composition of the plain graphs, and the union of the erred threads. It is the
paper's composition on compatible pairs only: `F` an execution of the residual
program of an execution `E` (no thread that has erred in `E` has an event in
`F`). If an erred thread of `E` had events in `F`, the error would be moved
after them; the statements of this library use it on compatible pairs only. -/
def EGraph.comp (E F : EGraph) : EGraph := ⟨E.G.comp F.G, E.errs ∪ F.errs⟩

/-- `Ψ⁻¹` preserves the size on `D̂`. -/
theorem size_psiInv {H : Graph} (hH : DHatTail m H) : (H.psiInv m).size = H.size := by
  have hev : (H.psiInv m).G.events = H.events.filter (fun e => m.isMark e = false) :=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have hinj : Set.InjOn TEv.tid ↑(H.events.filter (fun e => m.isMark e = true)) := by
    intro e he e' he' htid
    obtain ⟨he, hm⟩ := Finset.mem_filter.mp he
    obtain ⟨he', hm'⟩ := Finset.mem_filter.mp he'
    obtain ⟨t, ht⟩ := m.isMark_eq_true_iff.mp hm
    obtain ⟨t', ht'⟩ := m.isMark_eq_true_iff.mp hm'
    have h1 := (hH.spec he ht).1
    have h2 := (hH.spec he' ht').1
    have htt : t' = t := h2.symm.trans (htid.symm.trans h1)
    subst htt
    exact hH.unique he he' ht ht'
  have herr : (H.psiInv m).errs.card = (H.events.filter (fun e => m.isMark e = true)).card :=
    Finset.card_image_of_injOn hinj
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := H.events) (fun e => m.isMark e = false)
  have hneg : H.events.filter (fun e => ¬ m.isMark e = false) =
      H.events.filter (fun e => m.isMark e = true) :=
    Finset.filter_congr (fun e _ => by cases m.isMark e <;> simp)
  rw [hneg] at hsplit
  unfold EGraph.size Graph.size
  rw [hev, herr]
  omega

/-! ### Abstractions of simple programs -/

/-- An abstraction of a simple program (def:abstraction), on graphs with
error events. -/
structure SAbstraction (Q : SProgram) (A : Type) where
  /-- the abstraction function -/
  α : EGraph → A
  /-- representatives of the local states of `conf b` -/
  u : A → Tid → List (Option Val)
  /-- the memory of `conf b` -/
  μ : A → Loc → Val
  /-- `conf ∘ α = h` -/
  hconf : ∀ E, Q.ExecESC E →
    (∀ t ∈ Q.threads, ∀ x, Q.step t (u (α E) t ++ x) = Q.step t (E.trace t ++ x)) ∧
      μ (α E) = E.G.memOf

/-- `Bad` is `α`-determined by `Abad`. -/
def SAbstraction.Determines {A : Type} (Abs : SAbstraction Q A) (Bad : Set EGraph)
    (Abad : Set A) : Prop :=
  ∀ E, Q.ExecESC E → (E ∈ Bad ↔ Abs.α E ∈ Abad)

/-- The residual program of `α(E)` is `Q_{h(E)}`. -/
theorem SAbstraction.res_eq {A : Type} (Abs : SAbstraction Q A) {E : EGraph}
    (hE : Q.ExecESC E) :
    Q.residual (Abs.u (Abs.α E)) (Abs.μ (Abs.α E)) = Q.residual E.trace E.G.memOf := by
  rw [(Abs.hconf E hE).2]
  exact SProgram.residual_eq_of (Abs.hconf E hE).1

/-! ### Enumerators of simple programs and `CheckE` -/

/-- An enumerator of graphs with error events (def:enumerator). -/
abbrev SEnumerator := SProgram → ℕ → List EGraph

namespace SEnumerator

/-- Complete on the class `C`. -/
def CompleteOn (En : SEnumerator) (C : SProgram → Prop) : Prop :=
  ∀ Q n, C Q → Q.Bounded n → ∀ F, Q.FullESC F → F ∈ En Q n

/-- Sound on the class `C`. -/
def SoundOn (En : SEnumerator) (C : SProgram → Prop) : Prop :=
  ∀ Q n, C Q → Q.Bounded n → ∀ F, F ∈ En Q n → Q.FullESC F

/-- Optimal on the class `C`. -/
def OptimalOn (En : SEnumerator) (C : SProgram → Prop) : Prop :=
  ∀ Q n, C Q → Q.Bounded n → (En Q n).Nodup

end SEnumerator

/-- cor:errenc with the explorer, as an `SEnumerator`: complete on `NoMark`. -/
theorem encEnum_completeOn :
    SEnumerator.CompleteOn (encEnum m exploreC) (SProgram.NoMark m) :=
  fun _ _ hQ hn _ hF => encEnum_complete m exploreC_complete hQ hn hF

/-- ... sound on `NoMark`. -/
theorem encEnum_soundOn : SEnumerator.SoundOn (encEnum m exploreC) (SProgram.NoMark m) :=
  fun _ _ hQ hn _ hF => encEnum_sound m exploreC_sound hQ hn hF

/-- ... optimal on `NoMark`. -/
theorem encEnum_optimalOn : SEnumerator.OptimalOn (encEnum m exploreC) (SProgram.NoMark m) :=
  fun _ _ hQ hn => encEnum_optimal m exploreC_sound exploreC_optimal hQ hn

variable {A : Type}

/-- The triples `(b, κ, F)` of `CheckE`; `F` is a graph with error events. -/
def checkItemsE (En : SEnumerator) (Q : SProgram) (B : List A)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (K : ℕ) :
    List (A × (Tid → ℕ) × EGraph) :=
  B.flatMap (fun b => (budgets Q.threads K).flatMap (fun κ =>
    ((En ((Q.residual (u b) (μ b)).trunc κ) K).filter (fun F => decide (F.size ≤ K + 1))).map
      (fun F => (b, κ, F))))

/-- The two tests of `Check` on one graph with error events. -/
def checkOKE [DecidableEq A] (B : List A) (abad : A → Bool) (f : A → EGraph → A) (K : ℕ)
    (b : A) (F : EGraph) : Bool :=
  if F.size = K + 1 then decide (f b F ∈ B) else !abad (f b F)

/-- `Check` of cor:enum, with its tests on graphs with error events (reading
R1 of dpor.tex:678-695: the enumerated graphs are decoded before the tests). -/
def CheckE [DecidableEq A] (En : SEnumerator) (Q : SProgram) (B : List A) (abad : A → Bool)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (f : A → EGraph → A) (K : ℕ) :
    Bool × ℕ :=
  (checkItemsE En Q B u μ K).foldl
    (fun acc x => (checkOKE B abad f K x.1 x.2.2 && acc.1, acc.2 + 1))
    (true, 0)

/-- The verdict of `CheckE`: all tests succeed. -/
theorem checkE_fst [DecidableEq A] (En : SEnumerator) (Q : SProgram) (B : List A)
    (abad : A → Bool) (u : A → Tid → List (Option Val)) (μ : A → Loc → Val)
    (f : A → EGraph → A) (K : ℕ) :
    (CheckE En Q B abad u μ f K).1 =
      (checkItemsE En Q B u μ K).all (fun x => checkOKE B abad f K x.1 x.2.2) := by
  have h := foldl_check (checkItemsE En Q B u μ K)
    (fun x => checkOKE B abad f K x.1 x.2.2) (true, 0)
  unfold CheckE
  rw [h]
  simp

/-- The number of evaluations of `CheckE` is the number of triples. -/
theorem checkE_count [DecidableEq A] (En : SEnumerator) (Q : SProgram) (B : List A)
    (abad : A → Bool) (u : A → Tid → List (Option Val)) (μ : A → Loc → Val)
    (f : A → EGraph → A) (K : ℕ) :
    (CheckE En Q B abad u μ f K).2 = (checkItemsE En Q B u μ K).length := by
  have h := foldl_check (checkItemsE En Q B u μ K)
    (fun x => checkOKE B abad f K x.1 x.2.2) (true, 0)
  unfold CheckE
  rw [h]
  simp

/-- For an enumerator complete on `C`, a full execution of size at most
`K + 1` of a budget program in `C` of an element of `B` is among the
triples. -/
theorem checkItemsE_complete {En : SEnumerator} {C : SProgram → Prop}
    (hEn : En.CompleteOn C) {B : List A} {u : A → Tid → List (Option Val)}
    {μ : A → Loc → Val} {K : ℕ} {b : A} (hb : b ∈ B) {κ : Tid → ℕ}
    (hκ : IsBudget Q.threads K κ) (hC : C ((Q.residual (u b) (μ b)).trunc κ)) {F : EGraph}
    (hF : ((Q.residual (u b) (μ b)).trunc κ).FullESC F) (hsz : F.size ≤ K + 1) :
    (b, κ, F) ∈ checkItemsE En Q B u μ K :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨κ,
    (mem_budgets Q.threads_nodup).mpr hκ, List.mem_map.mpr ⟨F, List.mem_filter.mpr
      ⟨hEn _ K hC (SProgram.trunc_bounded _ hκ.le) F hF, decide_eq_true hsz⟩, rfl⟩⟩⟩

/-! ### A run -/

namespace Examples

set_option linter.hashCommand false

-- `errP` (one thread: read `0`, fail if it read `0`), one element `false`
-- ("no thread has erred"), `K = 2`: the only triple is the full execution
-- with the error event, of size `K + 1 = 3`; its value `true` is not in `B`,
-- so `CheckE` rejects after one evaluation. Rejection is the right answer:
-- `errP` is not safe (it reads `0` from the initial memory and fails). This is
-- one run of the checker (an evaluation), not an instance of the soundness
-- theorem.
#guard CheckE (encEnum Assert.mk exploreC) errP [false] (fun a => a) (fun _ _ => [])
  (fun _ _ => 0) (fun _ F => decide F.errs.Nonempty) 2 == (false, 1)

/-- One thread: it reads the location `0` and fails if the read returned `1`.
The memory is `0` everywhere, so the thread never fails. -/
def okP : SProgram where
  threads := [0]
  threads_nodup := by decide
  step := fun t u =>
    if t = 0 then
      if u = [] then some (.read 0) else if u = [some 1] then some .err else none
    else none
  mem := fun _ => 0
  step_none := by
    intro t ht
    have : t ≠ 0 := by simpa using ht
    simp [this]
  stop := by
    intro t u _
    have h1 : u ++ [none] ≠ [] := by simp
    have h2 : u ++ [none] ≠ [some 1] := by
      intro h
      have := congrArg List.getLast? h
      simp at this
    simp [h1, h2]

-- `okP`, one element `false`, `K = 1`: the only triple is the full execution
-- (the read alone, no error event), of size `K + 1 = 2`; its value `false` is
-- in `B`, so `CheckE` accepts after one evaluation. This is one run of the
-- checker (an evaluation), not an instance of the soundness theorem.
#guard CheckE (encEnum Assert.mk exploreC) okP [false] (fun a => a) (fun _ _ => [])
  (fun _ _ => 0) (fun _ F => decide F.errs.Nonempty) 1 == (true, 1)

end Examples

end Trust
