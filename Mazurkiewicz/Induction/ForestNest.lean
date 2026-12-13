import Mazurkiewicz.Induction.Forest

/-!
# Nesting of the trees of the forest for closed budgets

The scheduler order of the port is thread first. A budget `κ` is closed for
`P` if every position of a thread of `P` that is before a position within the
budget is within the budget (`Program.ClosedBudget`). Under thread first this
means that only the least thread of `P` can have a positive budget
(`Program.closedBudget_iff`), so the statements below are about a small class
of budgets; their proofs use the order only through `nextLt_total`, the
definition of `nextLt` (to read off the threads of two compared events) and
the definition of closedness.

* `Program.mem_avail_trunc_iff`: the available events of `P|κ`.
* `Program.IsNext.of_trunc`: for a closed budget, the next event of `P|κ` is
  the next event of `P`.
* `StepL.of_trunc`, `Reach.of_trunc`: for a closed budget, a step of `P|κ` is
  a step of `P`, and the tree of `P|κ` is part of the tree of `P`.
* `Program.trunc_trunc`, `Reach.trunc_mono`: for `κ ≤ κ'` and `κ` closed, the
  tree of `P|κ` is part of the tree of `P|κ'`.

Without closedness the inclusion fails (two threads that write for ever,
budgets `(1,1)` and `(2,1)`).
-/

namespace Trust

open Program

variable {P : Program} {M : Model}

/-- The budget `κ` is closed for `P` under the scheduler order of the port
(thread first): a position of a thread of `P` that is before a position
within the budget is within the budget. -/
def Program.ClosedBudget (P : Program) (κ : Tid → ℕ) : Prop :=
  ∀ t ∈ P.threads, ∀ t' ∈ P.threads, ∀ i j : ℕ,
    i < κ t → (t' < t ∨ (t' = t ∧ j < i)) → j < κ t'

/-- Under thread first, a budget is closed iff no thread of `P` is below a
thread of `P` with a positive budget. -/
theorem Program.closedBudget_iff {κ : Tid → ℕ} :
    P.ClosedBudget κ ↔ ∀ t ∈ P.threads, 0 < κ t → ∀ t' ∈ P.threads, ¬ t' < t := by
  constructor
  · intro h t ht hpos t' ht' hlt
    exact Nat.lt_irrefl _ (h t ht t' ht' 0 (κ t') hpos (Or.inl hlt))
  · intro h t ht t' ht' i j hi hlt
    rcases hlt with hlt | ⟨rfl, hji⟩
    · exact absurd hlt (h t ht (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) t' ht')
    · exact Nat.lt_trans hji hi

/-- The available events of `P|κ` are the available events of `P` within the
budget. -/
theorem Program.mem_avail_trunc_iff {κ : Tid → ℕ} {G : Graph} {e : TEv} :
    e ∈ (P.trunc κ).avail G ↔ e ∈ P.avail G ∧ e.idx < κ e.tid := by
  rw [mem_avail_iff, mem_avail_iff]
  constructor
  · rintro ⟨ht, hi, hs⟩
    obtain ⟨hlt, hs'⟩ := trunc_step_eq_some.mp hs
    rw [Graph.trace_length] at hlt
    exact ⟨⟨ht, hi, hs'⟩, hi ▸ hlt⟩
  · rintro ⟨⟨ht, hi, hs⟩, hlt⟩
    refine ⟨ht, hi, trunc_step_eq_some.mpr ⟨?_, hs⟩⟩
    rw [Graph.trace_length]
    exact hi ▸ hlt

/-- For a closed budget, the next event of `P|κ` is the next event of `P`. -/
theorem Program.IsNext.of_trunc {κ : Tid → ℕ} (hκ : P.ClosedBudget κ) {G : Graph} {e : TEv}
    (h : (P.trunc κ).IsNext G e) : P.IsNext G e := by
  obtain ⟨he, hmin⟩ := h
  obtain ⟨heP, hlt⟩ := mem_avail_trunc_iff.mp he
  refine ⟨heP, fun e' he' hne => ?_⟩
  by_cases hb : e'.idx < κ e'.tid
  · exact hmin e' (mem_avail_trunc_iff.mpr ⟨he', hb⟩) hne
  · rcases nextLt_total (Ne.symm hne) with h1 | h1
    · exact h1
    · exfalso
      have htid : e'.tid ≠ e.tid := fun heq => hne (avail_tid_inj he' heP heq)
      have hlt' : e'.tid < e.tid := by
        rcases h1 with h1 | h1 | h1
        · exact h1
        · exact absurd h1.1 htid
        · exact absurd h1.1 htid
      exact hb (hκ e.tid (mem_avail_iff.mp heP).1 e'.tid (mem_avail_iff.mp he').1 e.idx e'.idx
        hlt (Or.inl hlt'))

/-- For a closed budget, a step of `P|κ` is a step of `P`. -/
theorem StepL.of_trunc {κ : Tid → ℕ} (hκ : P.ClosedBudget κ) {c c' : Config} {e : TEv}
    {k : Kind} (h : StepL (P.trunc κ) M c e k c') : StepL P M c e k c' := by
  cases h with
  | read h0 h1 h2 h3 h4 => exact .read h0 (h1.of_trunc hκ) h2 h3 h4
  | write h0 h1 h2 h3 h4 => exact .write h0 (h1.of_trunc hκ) h2 h3 h4
  | revisit h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact .revisit h0 (h1.of_trunc hκ) h2 h3 h4 h5 h6 h7 h8

/-- For a closed budget, the tree of `P|κ` is part of the tree of `P`. -/
theorem Reach.of_trunc {κ : Tid → ℕ} (hκ : P.ClosedBudget κ) {c : Config}
    (h : Reach (P.trunc κ) M c) : Reach P M c := by
  unfold Reach at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨e, k, hs⟩ := hs
    exact Relation.ReflTransGen.tail ih ⟨e, k, hs.of_trunc hκ⟩

/-- Truncating twice: the smaller budget wins. -/
theorem Program.trunc_trunc {κ κ' : Tid → ℕ} (hle : ∀ t, κ t ≤ κ' t) :
    (P.trunc κ').trunc κ = P.trunc κ := by
  unfold trunc
  congr 1
  funext t u
  by_cases h : u.length < κ t
  · simp [h, Nat.lt_of_lt_of_le h (hle t)]
  · simp [h]

/-- Nesting for closed budgets: if `κ ≤ κ'` and `κ` is closed, the tree of
`P|κ` is part of the tree of `P|κ'`. -/
theorem Reach.trunc_mono {κ κ' : Tid → ℕ} (hκ : P.ClosedBudget κ) (hle : ∀ t, κ t ≤ κ' t)
    {c : Config} (h : Reach (P.trunc κ) M c) : Reach (P.trunc κ') M c := by
  rw [← trunc_trunc hle] at h
  exact h.of_trunc (P := P.trunc κ') hκ

end Trust
