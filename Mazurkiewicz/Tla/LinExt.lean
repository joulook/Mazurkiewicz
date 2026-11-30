import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Linear extensions are connected by swaps

`tla-popl`, Lemma 1.1: two linear extensions of a strict partial order on a
finite set are connected by exchanges of adjacent incomparable elements, and
every word on the way is a linear extension.

A list `l` is a linear extension of `r` when no element is `r`-before an
earlier one: `l.Pairwise (fun a b => ¬ r b a)`. For a list without repetition
that lists the carrier of an irreflexive `r`, this is the text's condition
"`r a b` implies that `a` stands before `b`". The lemma needs no property of
`r`.
-/

namespace Tla

variable {α : Type*}

open Relation

/-- `l` lists its elements compatibly with `r`: no element is `r`-before an
earlier one. -/
def LinExt (r : α → α → Prop) (l : List α) : Prop := l.Pairwise fun a b => ¬ r b a

/-- One exchange of two adjacent `r`-incomparable elements. -/
def Swap (r : α → α → Prop) (u u' : List α) : Prop :=
  ∃ l₁ l₂ a b, u = l₁ ++ a :: b :: l₂ ∧ u' = l₁ ++ b :: a :: l₂ ∧ ¬ r a b ∧ ¬ r b a

theorem Swap.cons {r : α → α → Prop} {u u' : List α} (h : Swap r u u') (x : α) :
    Swap r (x :: u) (x :: u') := by
  obtain ⟨l₁, l₂, a, b, rfl, rfl, hab, hba⟩ := h
  exact ⟨x :: l₁, l₂, a, b, rfl, rfl, hab, hba⟩

theorem Swap.perm {r : α → α → Prop} {u u' : List α} (h : Swap r u u') : u.Perm u' := by
  obtain ⟨l₁, l₂, a, b, rfl, rfl, -, -⟩ := h
  exact List.Perm.append_left l₁ (List.Perm.swap b a l₂)

/-- An exchange of incomparable neighbours keeps a linear extension. -/
theorem Swap.linExt {r : α → α → Prop} {u u' : List α} (h : Swap r u u') (hu : LinExt r u) :
    LinExt r u' := by
  obtain ⟨l₁, l₂, a, b, rfl, rfl, hab, -⟩ := h
  unfold LinExt at hu ⊢
  rw [List.pairwise_append] at hu ⊢
  obtain ⟨h1, h2, h3⟩ := hu
  rw [List.pairwise_cons, List.pairwise_cons] at h2
  obtain ⟨ha, hb, h4⟩ := h2
  refine ⟨h1, ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, h4⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact hb c hc
    · intro c hc
      exact ha c (List.mem_cons_of_mem _ hc)
  · intro c hc d hd
    apply h3 c hc d
    simp only [List.mem_cons] at hd ⊢
    tauto

theorem swaps_linExt {r : α → α → Prop} {u u' : List α} (h : ReflTransGen (Swap r) u u')
    (hu : LinExt r u) : LinExt r u' := by
  induction h with
  | refl => exact hu
  | tail _ hs ih => exact hs.linExt ih

theorem swaps_cons {r : α → α → Prop} {u u' : List α} (h : ReflTransGen (Swap r) u u') (x : α) :
    ReflTransGen (Swap r) (x :: u) (x :: u') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.cons x)

/-- An element that is incomparable with everything before it moves to the
front. -/
theorem swaps_bubble {r : α → α → Prop} (x : α) (l₂ : List α) :
    ∀ (l₀ l₁ : List α), (∀ y ∈ l₁, ¬ r x y ∧ ¬ r y x) →
      ReflTransGen (Swap r) (l₀ ++ (l₁ ++ x :: l₂)) (l₀ ++ x :: (l₁ ++ l₂)) := by
  intro l₀ l₁
  induction l₁ generalizing l₀ with
  | nil => intro _; exact ReflTransGen.refl
  | cons y l₁ ih =>
    intro h
    have h1 := ih (l₀ ++ [y]) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have e1 : l₀ ++ (y :: l₁ ++ x :: l₂) = l₀ ++ [y] ++ (l₁ ++ x :: l₂) := by simp
    have e2 : l₀ ++ [y] ++ x :: (l₁ ++ l₂) = l₀ ++ y :: x :: (l₁ ++ l₂) := by simp
    rw [e1]
    rw [e2] at h1
    refine h1.tail ⟨l₀, l₁ ++ l₂, y, x, rfl, ?_, (h y List.mem_cons_self).2,
      (h y List.mem_cons_self).1⟩
    simp

/-- Lemma 1.1: two linear extensions with the same elements are connected by
exchanges of adjacent incomparable elements. By `swaps_linExt`, every list on
the way is a linear extension. -/
theorem linExt_connected {r : α → α → Prop} {u v : List α} (hu : LinExt r u) (hv : LinExt r v)
    (hperm : u.Perm v) (hnd : u.Nodup) : ReflTransGen (Swap r) u v := by
  induction v generalizing u with
  | nil =>
    rw [List.perm_nil.mp hperm]
  | cons x v ih =>
    have hx : x ∈ u := hperm.symm.subset List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have hu' := hu
    unfold LinExt at hu' hv
    rw [List.pairwise_append] at hu'
    obtain ⟨-, -, h3⟩ := hu'
    rw [List.pairwise_cons] at hv
    obtain ⟨hvx, hv'⟩ := hv
    have hxl : x ∉ l₁ := by
      intro hmem
      have := List.nodup_append.mp hnd
      exact this.2.2 x hmem x List.mem_cons_self rfl
    have hinc : ∀ y ∈ l₁, ¬ r x y ∧ ¬ r y x := by
      intro y hy
      refine ⟨h3 y hy x List.mem_cons_self, ?_⟩
      have hyv : y ∈ x :: v := hperm.subset (List.mem_append_left _ hy)
      rcases List.mem_cons.mp hyv with rfl | hyv
      · exact absurd hy hxl
      · exact hvx y hyv
    have hb := swaps_bubble (r := r) x l₂ [] l₁ hinc
    simp only [List.nil_append] at hb
    have hsub : (l₁ ++ l₂).Sublist (l₁ ++ x :: l₂) :=
      List.Sublist.append_left (List.sublist_cons_self x l₂) l₁
    have hperm' : (l₁ ++ l₂).Perm v :=
      List.Perm.cons_inv ((List.perm_middle.symm).trans hperm)
    have hrest := ih (List.Pairwise.sublist hsub hu) hv' hperm' (hnd.sublist hsub)
    exact hb.trans (swaps_cons hrest x)

end Tla
