import Mazurkiewicz.Mixed.Proof.RevReplay
import Mazurkiewicz.Must.GetNext

/-!
# Mixed: `del_iffX`, `delList_eqX`, `base_eqX` under explicit loop hypotheses

Must's `del_iff`, `delList_eq` and `base_eq` (`Must/GetNextRev.lean`) are stated under
`GetNext`'s `LoopInv`. Here the same conclusions are proved for the mixed configuration from the
*individual* facts that `LoopInv` supplies in Must, taken as named hypotheses (`DelHyp`). Each field
is an obligation for the loop invariant of Algorithm 2; the field docs name its Must source. The
proofs follow Must's line by line; `Must.idxOf_lt_iff_of_prefix` is reused.

* `DelHyp.del_iff`: `Deleted(H, r, e) = A \ {r}` (the causal partition);
* `DelHyp.delList_eq`: `r :: delList(H, r, e) = A` (the ordered-list equality);
* `DelHyp.mem_base`: the replay base is `c.E \ A`.

The position form (`del_iff_of_pos`) is kept as the step shared by the three.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q}

namespace Config

variable {H : Config Q} {r e : Ev Q} {C : Finset (Ev Q)}

/-- Position form: if the events placed after `r` are those outside `C` other than `r`. -/
theorem del_iff_of_pos (hpos : ∀ y ∈ H.G.events, H.pos r < H.pos y ↔ y ∉ C ∧ y ≠ r) {x : Ev Q} :
    x ∈ H.del r e ↔ x ∈ H.G.events ∧ x ∉ C ∧ x ≠ r ∧ x ≠ e ∧ ¬ H.G.porf x e := by
  rw [mem_del]
  constructor
  · rintro ⟨hx, hxe, hlt, hn⟩
    obtain ⟨h1, h2⟩ := (hpos x hx).mp hlt
    exact ⟨hx, h1, h2, hxe, hn⟩
  · rintro ⟨hx, h1, h2, hxe, hn⟩
    exact ⟨hx, hxe, (hpos x hx).mpr ⟨h1, h2⟩, hn⟩

/-- The facts about the deferred list `A` that Must's `LoopInv` provides, for the revisit of `r`
by `e = next(c)` in `H = c.add e none none none`. `O₀` is the insertion order of the
configuration `c₀` in which `r` was added. -/
structure DelHyp (c : Config Q) (O₀ : List (Ev Q)) (A : List (Ev Q)) (r e : Ev Q) : Prop where
  /-- `e` is not yet in `c` (`LoopInv.ns₀`) -/
  ne : e ∉ c.G.events
  /-- `r` is inserted right after `c₀` (`LoopInv.ord`, LI4) -/
  ord : O₀ ++ [r] <+: c.order
  /-- `A` starts with `r` (`LoopInv.head`) -/
  head : ∃ A', A = r :: A'
  /-- `A` is duplicate-free (`LoopInv.nodup`) -/
  nodup : A.Nodup
  /-- `A ⊆ c.E` (`LoopInv.sub`) -/
  sub : ∀ x ∈ A, x ∈ c.G.events
  /-- `A` lists its events in insertion order (`LoopInv.filt`) -/
  filt : c.order.filter (fun x => decide (x ∈ A)) = A
  /-- no deferred event is in `c₀` (`LoopInv.disj` with `G_s ⊆ G_p`) -/
  disj : ∀ x ∈ A, x ∉ O₀
  /-- a deferred event is not causally before `e` (`LoopInv.disj` + `brk_porf`) -/
  np : ∀ x ∈ A, ¬ (c.add e none none none).G.porf x e
  /-- every other event added since `c₀` is causally before `e` (`mem_X` + `brk_porf'`) -/
  porf : ∀ x ∈ c.G.events, x ∉ O₀ → x ∉ A → (c.add e none none none).G.porf x e

variable {c : Config Q} {O₀ A : List (Ev Q)}

theorem DelHyp.r_mem (h : DelHyp c O₀ A r e) : r ∈ A := by
  obtain ⟨A', rfl⟩ := h.head
  exact List.mem_cons_self

theorem DelHyp.pos (hc : c.InvE M P) (h : DelHyp c O₀ A r e) :
    ∀ y ∈ (c.add e none none none).G.events, (c.add e none none none).pos r <
      (c.add e none none none).pos y ↔ y ∉ O₀ ∧ y ≠ r := by
  intro y hy
  have heo : e ∉ c.order := fun h' => h.ne ((hc.mem e).mp h')
  have hnd : (c.order ++ [e]).Nodup := List.nodup_append.mpr ⟨hc.nodup, List.nodup_singleton e,
    fun a ha b hb hab => heo (by rw [List.mem_singleton] at hb; subst hb; subst hab; exact ha)⟩
  have hyo : y ∈ c.order ++ [e] := by
    simp only [Config.add, add_events, Finset.mem_insert] at hy
    rw [List.mem_append, List.mem_singleton, hc.mem]
    exact hy.symm
  exact Must.idxOf_lt_iff_of_prefix hnd (h.ord.trans (List.prefix_append _ _)) hyo

/-- `del_iffX` (Must's `del_iff`): `Deleted(H, r, e) = A \ {r}`. -/
theorem DelHyp.del_iff (hc : c.InvE M P) (h : DelHyp c O₀ A r e) {x : Ev Q} :
    x ∈ (c.add e none none none).del r e ↔ x ∈ A ∧ x ≠ r := by
  rw [mem_del]
  constructor
  · rintro ⟨hxH, hxe, hpx, hnp⟩
    have hxc : x ∈ c.G.events := by
      simp only [Config.add, add_events, Finset.mem_insert] at hxH
      exact hxH.resolve_left hxe
    obtain ⟨hx0, hxr⟩ := (h.pos hc x hxH).mp hpx
    by_cases hxA : x ∈ A
    · exact ⟨hxA, hxr⟩
    · exact absurd (h.porf x hxc hx0 hxA) hnp
  · rintro ⟨hxA, hxr⟩
    have hxc := h.sub x hxA
    have hxH : x ∈ (c.add e none none none).G.events := by
      simp only [Config.add, add_events, Finset.mem_insert]; exact Or.inr hxc
    exact ⟨hxH, fun he => h.ne (he ▸ hxc), (h.pos hc x hxH).mpr ⟨h.disj x hxA, hxr⟩, h.np x hxA⟩

/-- `delList_eqX` (Must's `delList_eq`): `r :: delList(H, r, e) = A`. -/
theorem DelHyp.delList_eq (hc : c.InvE M P) (h : DelHyp c O₀ A r e) :
    r :: (c.add e none none none).delList r e = A := by
  obtain ⟨A'', hA⟩ := h.head
  have hnd := h.nodup
  rw [hA] at hnd
  have hr : r ∉ A'' := (List.nodup_cons.mp hnd).1
  have hdel := fun x => h.del_iff hc (x := x)
  have hed : e ∉ (c.add e none none none).del r e := fun hd => h.ne (h.sub e ((hdel e).mp hd).1)
  unfold Config.delList
  change r :: (c.order ++ [e]).filter (fun d => decide (d ∈ (c.add e none none none).del r e)) = A
  have h1 : c.order.filter (fun d => decide (d ∈ (c.add e none none none).del r e)) =
      (c.order.filter (fun x => decide (x ∈ A))).filter (fun x => decide (x ≠ r)) := by
    rw [List.filter_filter]
    exact List.filter_congr fun x _ => by simp [hdel x, and_comm]
  rw [List.filter_append, h1, h.filt, hA, List.filter_cons_of_neg (by simp)]
  have h2 : A''.filter (fun x => decide (x ≠ r)) = A'' :=
    List.filter_eq_self.mpr fun x hxA => by
      simp only [ne_eq, decide_eq_true_eq]
      rintro rfl
      exact hr hxA
  rw [h2]
  simp [hed]

/-- `base_eqX` (Must's `base_eq`, event form): the replay base is `c.E \ A`. -/
theorem DelHyp.mem_base (hc : c.InvE M P) (h : DelHyp c O₀ A r e) {x : Ev Q} :
    x ∈ (c.add e none none none).base r e ↔ x ∈ c.G.events ∧ x ∉ A := by
  rw [Config.mem_base, h.del_iff hc]
  simp only [Config.add, add_events, Finset.mem_insert]
  constructor
  · rintro ⟨hxH, hxr, hxe, hxd⟩
    have hxc := hxH.resolve_left hxe
    exact ⟨hxc, fun hxA => hxd ⟨hxA, hxr⟩⟩
  · rintro ⟨hxc, hxA⟩
    exact ⟨Or.inr hxc, fun he => hxA (he ▸ h.r_mem), fun he => h.ne (he ▸ hxc),
      fun hd => hxA hd.1⟩

end Config

end Mixed.Pf
