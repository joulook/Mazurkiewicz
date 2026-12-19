import Mathlib.Computability.DFA

/-!
# Ranked alphabets, trees, algebras, deterministic bottom-up tree automata

`induction-popl`, `prelim.tex` sec:trees.

Paper items covered.

* def:trees (`prelim.tex:442–456`): `RankedAlphabet`, `Term`, `Algebra`,
  `PAlgebra`, `Algebra.eval`, `PAlgebra.eval`.
* The monadic case (`prelim.tex:458–461`): `monadic`, `Term.ofList`,
  `Term.toList`, `Term.equivList`.
* def:fta (`prelim.tex:463–472`): `DBUTA`, `DBUTA.run`, `DBUTA.lang`,
  `Recognizable`. For monadic alphabets, `recognizable_iff_dfa` relates
  `Recognizable` to Mathlib's `DFA`.

How the text is read here (differences from the paper).

* D1. `RankedAlphabet.Sym` is an arbitrary type; finiteness of `Σ` is not a
  field. No statement of this file needs it; the paper's notions are the
  instances with `[Finite S.Sym]`.
* D2. Arguments are functions `Fin (rk f) → _` rather than tuples `A^n`.
  Partial operations take values in `Option`.
* D3. `Σ_n` is the set `RankedAlphabet.ofRank S n`.
* D4. "Finite carrier" is not a field of `DBUTA`; it is the hypothesis
  `Finite Q` built into `Recognizable`. `Recognizable` does not require the
  alphabet to be finite (D1): the paper's `REC` is `Recognizable` together with
  `[Finite S.Sym]`.
* D5. `PDBUTA` (partial transitions) and its completion `PDBUTA.complete` with
  the non-final sink `none` are not paper notions; they are the general form of
  the first step of rem:readings (i) (`Induction/Readings.lean`).
* D6. A run is the state reached, `DBUTA.run t = ⟦t⟧_𝒬`, as in the paper's
  algebraic form. Nondeterministic automata (only cited in fact:recog) are not
  defined; fact:recog stays a citation.
* D7. Only the canonical monadic alphabet `monadic α` (`Sym = Option α`,
  `none` = `c` of rank 0, `some a` of rank 1) is formalised, not an arbitrary
  alphabet with one nullary symbol and all ranks `≤ 1`.

Conventions.

* D8. `Term.ofList` and `Term.toList` put the root, i.e. the outermost and last
  symbol, at the head of the list (as for `List Tid` in
  `Induction/MaxStep.lean`: head = last step). The paper's string
  `a_1 ⋯ a_n` of `a_n(⋯a_1(c)⋯)` is `(Term.toList t).reverse`. Mathlib's
  `DFA.eval` reads a list from its head, so a monadic tree is read from the
  leaf by `DFA.eval` on the reversed list.
-/

namespace Trust
namespace TA

/-! ### def:trees -/

/-- A ranked alphabet (def:trees). Finiteness of `Sym` is not part of the
structure (D1). -/
structure RankedAlphabet where
  /-- the symbols -/
  Sym : Type
  /-- the rank of a symbol -/
  rk : Sym → ℕ

variable {S : RankedAlphabet}

/-- `Σ_n` (def:trees). -/
def RankedAlphabet.ofRank (S : RankedAlphabet) (n : ℕ) : Set S.Sym := {f | S.rk f = n}

/-- Trees (terms) over `S` (def:trees): `f(t_1,…,t_n)` with `n = rk f`. -/
inductive Term (S : RankedAlphabet) : Type
  | node (f : S.Sym) (args : Fin (S.rk f) → Term S)

/-- An `S`-algebra with carrier `A` (def:trees). -/
structure Algebra (S : RankedAlphabet) (A : Type) where
  /-- the operation `f^𝒜` -/
  op : (f : S.Sym) → (Fin (S.rk f) → A) → A

/-- A partial `S`-algebra (def:trees). -/
structure PAlgebra (S : RankedAlphabet) (A : Type) where
  /-- the partial operation `f^𝒜` -/
  op : (f : S.Sym) → (Fin (S.rk f) → A) → Option A

/-- All arguments defined. -/
def optFin {A : Type} {n : ℕ} (v : Fin n → Option A) : Option (Fin n → A) :=
  if h : ∀ i, (v i).isSome then some (fun i => (v i).get (h i)) else none

theorem optFin_some {A : Type} {n : ℕ} (v : Fin n → A) :
    optFin (fun i => some (v i)) = some v := by
  unfold optFin
  split
  · rfl
  · next h => exact (h fun _ => rfl).elim

/-- `⟦t⟧_𝒜` (def:trees). -/
def Algebra.eval {A : Type} (𝒜 : Algebra S A) : Term S → A
  | .node f ts => 𝒜.op f (fun i => 𝒜.eval (ts i))

/-- `⟦t⟧_𝒜` in a partial algebra: `none` if an argument is undefined or the
operation is undefined at the arguments (def:trees). -/
def PAlgebra.eval {A : Type} (𝒜 : PAlgebra S A) : Term S → Option A
  | .node f ts => (optFin (fun i => 𝒜.eval (ts i))).bind (𝒜.op f)

theorem Algebra.eval_node {A : Type} (𝒜 : Algebra S A) (f : S.Sym)
    (ts : Fin (S.rk f) → Term S) :
    𝒜.eval (.node f ts) = 𝒜.op f (fun i => 𝒜.eval (ts i)) := rfl

theorem PAlgebra.eval_node {A : Type} (𝒜 : PAlgebra S A) (f : S.Sym)
    (ts : Fin (S.rk f) → Term S) :
    𝒜.eval (.node f ts) = (optFin (fun i => 𝒜.eval (ts i))).bind (𝒜.op f) := rfl

/-- A total algebra is a partial algebra whose operations are defined. -/
def Algebra.toPAlgebra {A : Type} (𝒜 : Algebra S A) : PAlgebra S A where
  op f v := some (𝒜.op f v)

theorem Algebra.toPAlgebra_eval {A : Type} (𝒜 : Algebra S A) (t : Term S) :
    𝒜.toPAlgebra.eval t = some (𝒜.eval t) := by
  induction t with
  | node f ts ih =>
    rw [PAlgebra.eval_node, funext ih, optFin_some (fun i => 𝒜.eval (ts i))]
    rfl

/-! ### def:fta -/

/-- A deterministic bottom-up tree automaton (def:fta, algebraic form): an
`S`-algebra on the states and the final states. The paper's "finite carrier"
is the hypothesis `Finite Q` (D4), not a field. -/
structure DBUTA (S : RankedAlphabet) (Q : Type) where
  /-- the algebra `𝒬` -/
  alg : Algebra S Q
  /-- the final states `F` -/
  final : Set Q

/-- The state reached on `t`: `⟦t⟧_𝒬`. -/
def DBUTA.run {Q : Type} (A : DBUTA S Q) (t : Term S) : Q := A.alg.eval t

/-- `L(𝒜)` (def:fta). -/
def DBUTA.lang {Q : Type} (A : DBUTA S Q) : Set (Term S) := {t | A.run t ∈ A.final}

/-- `REC` (def:fta): recognised by a deterministic bottom-up automaton with a
finite set of states (the alphabet need not be finite, D4). -/
def Recognizable (L : Set (Term S)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : DBUTA S Q), A.lang = L

/-- A partial deterministic bottom-up automaton: transitions may be undefined
(the shape of a certificate's `δ`). Not a paper notion (D5). -/
structure PDBUTA (S : RankedAlphabet) (Q : Type) where
  /-- the partial algebra of transitions -/
  alg : PAlgebra S Q
  /-- the final states -/
  final : Set Q

/-- The partial run. -/
def PDBUTA.prun {Q : Type} (A : PDBUTA S Q) (t : Term S) : Option Q := A.alg.eval t

/-- Completion with the non-final sink `none` (rem:readings (i), first step;
D5). -/
def PDBUTA.complete {Q : Type} (A : PDBUTA S Q) : DBUTA S (Option Q) where
  alg := ⟨fun f v => (optFin v).bind (A.alg.op f)⟩
  final := Option.some '' A.final

theorem PDBUTA.complete_run {Q : Type} (A : PDBUTA S Q) (t : Term S) :
    A.complete.run t = A.prun t := by
  induction t with
  | node f ts ih =>
    change (optFin (fun i => A.complete.run (ts i))).bind (A.alg.op f) =
      (optFin (fun i => A.prun (ts i))).bind (A.alg.op f)
    rw [funext ih]

theorem PDBUTA.none_not_mem_final {Q : Type} (A : PDBUTA S Q) :
    (none : Option Q) ∉ A.complete.final := by
  rintro ⟨q, -, h⟩
  cases h

theorem PDBUTA.mem_complete_lang {Q : Type} (A : PDBUTA S Q) (t : Term S) :
    t ∈ A.complete.lang ↔ ∃ q, A.prun t = some q ∧ q ∈ A.final := by
  change A.complete.run t ∈ Option.some '' A.final ↔ _
  rw [A.complete_run]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, h.symm, hq⟩
  · rintro ⟨q, h, hq⟩
    exact ⟨q, hq, h.symm⟩

/-! ### Monadic alphabets (text after def:trees) -/

/-- The monadic alphabet over `α` (D7): `none` is the nullary symbol `c`,
`some a` is the unary symbol `a`. -/
def monadic (α : Type) : RankedAlphabet where
  Sym := Option α
  rk := fun o => o.elim 0 (fun _ => 1)

variable {α : Type}

/-- The tree of a list; the head of the list is the root (D8). -/
def Term.ofList : List α → Term (monadic α)
  | [] => .node none Fin.elim0
  | a :: w => .node (some a) (fun _ => Term.ofList w)

/-- The list of a monadic tree, root first (D8). -/
def Term.toList : Term (monadic α) → List α
  | .node none _ => []
  | .node (some a) ts => a :: Term.toList (ts ⟨0, Nat.one_pos⟩)

theorem Term.toList_ofList (w : List α) : (Term.ofList w).toList = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a :: (Term.ofList w).toList = a :: w
    rw [ih]

theorem Term.ofList_toList (t : Term (monadic α)) : Term.ofList t.toList = t := by
  induction t with
  | node f ts ih =>
    cases f with
    | none =>
      change Term.node (S := monadic α) none Fin.elim0 = Term.node none ts
      congr 1
      funext i
      exact i.elim0
    | some a =>
      change Term.node (S := monadic α) (some a)
          (fun _ => Term.ofList (Term.toList (ts ⟨0, Nat.one_pos⟩))) = Term.node (some a) ts
      congr 1
      funext i
      have hi : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst hi
      exact ih _

/-- Monadic trees are words (the paper's string `a_1 ⋯ a_n` of
`a_n(⋯a_1(c)⋯)` is `(toList t).reverse`, D8). -/
def Term.equivList : Term (monadic α) ≃ List α where
  toFun := Term.toList
  invFun := Term.ofList
  left_inv := Term.ofList_toList
  right_inv := Term.toList_ofList

theorem PAlgebra.eval_ofList_nil {A : Type} (𝒜 : PAlgebra (monadic α) A) :
    𝒜.eval (Term.ofList []) = 𝒜.op none Fin.elim0 := by
  change (optFin (fun i : Fin 0 => 𝒜.eval (Fin.elim0 i))).bind (𝒜.op none) = _
  unfold optFin
  split
  · change 𝒜.op none _ = 𝒜.op none Fin.elim0
    congr 1
    funext i
    exact i.elim0
  · next h => exact (h fun i => i.elim0).elim

theorem PAlgebra.eval_ofList_cons {A : Type} (𝒜 : PAlgebra (monadic α) A) (a : α)
    (w : List α) :
    𝒜.eval (Term.ofList (a :: w)) =
      (𝒜.eval (Term.ofList w)).bind (fun x => 𝒜.op (some a) (fun _ => x)) := by
  change (optFin (fun _ : Fin 1 => 𝒜.eval (Term.ofList w))).bind (𝒜.op (some a)) = _
  cases 𝒜.eval (Term.ofList w) with
  | none =>
    unfold optFin
    split
    · next h => exact absurd (h 0) (by simp)
    · rfl
  | some x =>
    unfold optFin
    split
    · rfl
    · next h => exact (h fun _ => rfl).elim

/-- A monadic bottom-up automaton is a word automaton reading from the leaf. -/
def DBUTA.toDFA {Q : Type} (A : DBUTA (monadic α) Q) : DFA α Q where
  step q a := A.alg.op (some a) (fun _ => q)
  start := A.alg.op none Fin.elim0
  accept := A.final

/-- A word automaton as a monadic bottom-up automaton. -/
def ofDFA {Q : Type} (M : DFA α Q) : DBUTA (monadic α) Q where
  alg := ⟨fun f v => match f, v with
    | none, _ => M.start
    | some a, v => M.step (v ⟨0, Nat.one_pos⟩) a⟩
  final := M.accept

theorem DBUTA.run_ofList {Q : Type} (A : DBUTA (monadic α) Q) (w : List α) :
    A.run (Term.ofList w) = A.toDFA.eval w.reverse := by
  induction w with
  | nil =>
    change A.alg.op none (fun i => A.alg.eval (Fin.elim0 i)) = A.alg.op none Fin.elim0
    congr 1
    funext i
    exact i.elim0
  | cons a w ih =>
    rw [List.reverse_cons, DFA.eval_append_singleton, ← ih]
    rfl

theorem DBUTA.mem_lang_ofList {Q : Type} (A : DBUTA (monadic α) Q) (w : List α) :
    Term.ofList w ∈ A.lang ↔ w.reverse ∈ A.toDFA.accepts := by
  rw [DFA.mem_accepts, ← A.run_ofList]
  rfl

theorem ofDFA_run {Q : Type} (M : DFA α Q) (w : List α) :
    (ofDFA M).run (Term.ofList w) = M.eval w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, DFA.eval_append_singleton, ← ih]
    rfl

theorem toDFA_ofDFA {Q : Type} (M : DFA α Q) : (ofDFA M).toDFA = M := by
  cases M
  rfl

theorem ofDFA_toDFA_run {Q : Type} (A : DBUTA (monadic α) Q) (t : Term (monadic α)) :
    (ofDFA A.toDFA).run t = A.run t := by
  rw [← Term.ofList_toList t, ofDFA_run, A.run_ofList]

/-- For monadic alphabets, `Recognizable` is the regularity (by a `DFA` with
finitely many states) of the reversed words (D8). -/
theorem recognizable_iff_dfa (L : Set (Term (monadic α))) :
    Recognizable L ↔ ∃ (Q : Type) (_ : Finite Q) (M : DFA α Q),
      ∀ w, Term.ofList w ∈ L ↔ w.reverse ∈ M.accepts := by
  constructor
  · rintro ⟨Q, hQ, A, rfl⟩
    exact ⟨Q, hQ, A.toDFA, A.mem_lang_ofList⟩
  · rintro ⟨Q, hQ, M, hM⟩
    refine ⟨Q, hQ, ofDFA M, ?_⟩
    ext t
    rw [← Term.ofList_toList t, hM, DFA.mem_accepts, ← ofDFA_run]
    rfl

end TA
end Trust
