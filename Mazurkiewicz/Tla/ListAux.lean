import Mazurkiewicz.Lib.ListOrder

/-!
# Two facts on lists without repetition

Used for coherence lists: the last element is the one after which nothing
comes, and the elements before a given element are the longest prefix that
avoids it.
-/

namespace Tla

variable {α : Type*} [DecidableEq α]

/-- In a list without repetition, an element after which no element comes is
the last element. -/
theorem getLast?_eq_of_not_before {l : List α} (hl : l.Nodup) {w : α} (hw : w ∈ l)
    (h : ∀ y ∈ l, ¬ l.Before w y) : l.getLast? = some w := by
  have hne : l ≠ [] := List.ne_nil_of_mem hw
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  by_contra hne'
  rcases List.Before.total (List.getLast_mem hne) hw hne' with h1 | h1
  · exact List.not_before_getLast hl hne w h1
  · exact h _ (List.getLast_mem hne) h1

/-- In a list without repetition, the elements before `e` are the longest
prefix that does not contain `e`. -/
theorem filter_eq_takeWhile_ne {l : List α} (hl : l.Nodup) {e : α} (he : e ∈ l) {p : α → Bool}
    (hp : ∀ y ∈ l, p y = true ↔ l.Before y e) :
    l.filter p = l.takeWhile (fun y => decide (y ≠ e)) := by
  induction l with
  | nil => cases he
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.mp hl
    by_cases hbe : b = e
    · subst hbe
      have hpb : p b = false := by
        cases h : p b with
        | false => rfl
        | true => exact absurd ((hp b List.mem_cons_self).mp h) (List.Before.irrefl _ _)
      have hall : ∀ y ∈ l, p y = false := by
        intro y hy
        cases h : p y with
        | false => rfl
        | true =>
          have h' := (hp y (List.mem_cons_of_mem _ hy)).mp h
          rw [List.before_cons_iff] at h'
          rcases h' with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
          · exact absurd (h1 ▸ hy) hb
          · exact absurd rfl h2
      have hnil : l.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [hall y hy]
      simp [hpb, hnil]
    · have he' : e ∈ l := (List.mem_cons.mp he).resolve_left (Ne.symm hbe)
      have hpb : p b = true := (hp b List.mem_cons_self).mpr (List.before_cons_self he' hbe)
      have hp' : ∀ y ∈ l, p y = true ↔ l.Before y e := by
        intro y hy
        rw [hp y (List.mem_cons_of_mem _ hy), List.before_cons_iff_of_notMem hb]
        constructor
        · rintro (⟨h1, -⟩ | h)
          · exact absurd (h1 ▸ hy) hb
          · exact h
        · exact Or.inr
      simp [hpb, hbe, ih hl' he' hp']

/-- In a list without repetition, the elements up to and including `e` are
the longest prefix that does not contain `e`, followed by `e`. -/
theorem filter_eq_takeWhile_ne_append {l : List α} (hl : l.Nodup) {e : α} (he : e ∈ l)
    {p : α → Bool} (hp : ∀ y ∈ l, p y = true ↔ (l.Before y e ∨ y = e)) :
    l.filter p = l.takeWhile (fun y => decide (y ≠ e)) ++ [e] := by
  induction l with
  | nil => cases he
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.mp hl
    by_cases hbe : b = e
    · subst hbe
      have hpb : p b = true := (hp b List.mem_cons_self).mpr (Or.inr rfl)
      have hall : ∀ y ∈ l, p y = false := by
        intro y hy
        cases h : p y with
        | false => rfl
        | true =>
          rcases (hp y (List.mem_cons_of_mem _ hy)).mp h with h' | h'
          · rw [List.before_cons_iff] at h'
            rcases h' with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
            · exact absurd (h1 ▸ hy) hb
            · exact absurd rfl h2
          · exact absurd (h' ▸ hy) hb
      have hnil : l.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [hall y hy]
      simp [hpb, hnil]
    · have he' : e ∈ l := (List.mem_cons.mp he).resolve_left (Ne.symm hbe)
      have hpb : p b = true :=
        (hp b List.mem_cons_self).mpr (Or.inl (List.before_cons_self he' hbe))
      have hp' : ∀ y ∈ l, p y = true ↔ (l.Before y e ∨ y = e) := by
        intro y hy
        rw [hp y (List.mem_cons_of_mem _ hy), List.before_cons_iff_of_notMem hb]
        constructor
        · rintro ((⟨h1, -⟩ | h) | h)
          · exact absurd (h1 ▸ hy) hb
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      simp [hpb, hbe, ih hl' he' hp']

/-! ### The order of a concatenation -/

/-- An element of the first part is before an element that is only in the
second part. -/
theorem before_append_of_mem_left {l₁ l₂ : List α} {x y : α} (hx : x ∈ l₁) (hy : y ∉ l₁)
    (hy' : y ∈ l₂) : (l₁ ++ l₂).Before x y := by
  refine ⟨List.mem_append_left _ hx, List.mem_append_right _ hy', ?_⟩
  rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy]
  have := List.idxOf_lt_length_of_mem hx
  omega

/-- On the elements of the first part, the order is the order of the first part. -/
theorem before_append_left_iff {l₁ l₂ : List α} {x y : α} (hx : x ∈ l₁) (hy : y ∈ l₁) :
    (l₁ ++ l₂).Before x y ↔ l₁.Before x y := by
  unfold List.Before
  rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy]
  simp [hx, hy]

/-- On the elements outside the first part, the order is the order of the
second part. -/
theorem before_append_right_iff {l₁ l₂ : List α} {x y : α} (hx : x ∉ l₁) (hy : y ∉ l₁) :
    (l₁ ++ l₂).Before x y ↔ l₂.Before x y := by
  unfold List.Before
  rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
  simp [hx, hy]

end Tla
