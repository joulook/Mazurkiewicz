import Mazurkiewicz.Induction.Decide.Reach
import Mazurkiewicz.Induction.Budgets

/-!
# An exhaustive enumerator that is given no bound

`induction-popl`, `dpor.tex`, lem:exhaustive: "There is a complete, sound and
optimal enumerator" (def:enumerator), for plain programs under SC.

* `exists_layerC_nil`: for a bounded program, some layer `layerC Q k` of
  configurations is empty; `layerC_eq_nil_iff`: the layer `k` is empty iff
  `F^{k+1}(∅) = F^k(∅)`.
* `stopIdx Q h`: the least such `k`, found by search (`Nat.find`); it is the
  stabilisation index of the paper's proof. `card_lt_stopIdx`: every
  reachable graph has fewer than `stopIdx Q h` thread events.
* `exhaustive Q h`: TruSt's `exploreC` on the truncation of `Q` by
  `stopIdx Q h` events per thread.
* `exhaustive_spec`: `exhaustive Q h` lists, without repetition, exactly the
  full SC-consistent executions `Full(Q)`; `exhaustive_perm`: it is a
  permutation of `exploreC Q n` for any bound `n`.

What the enumerator is given, and what is claimed.

* The enumerator gets only the program `Q` and a proof `h : ∃ n, Q.Bounded n`.
  The proof is a `Prop`, erased at run time, and is used for termination of
  the search for `stopIdx` only: no numeric bound is supplied at run time.
  The existing `Enumerator := Program → ℕ → List Graph` takes the bound, so
  `exploreC_complete`/`exploreC_sound`/`exploreC_optimal` are not this lemma.
* `exhaustive` does not decide whether a program is bounded: boundedness is a
  hypothesis (as in the paper, which enumerates bounded programs).
* `stopIdx Q h` is a truncation bound for the reachable graphs
  (`card_lt_stopIdx`). It is NOT claimed that `Q.Bounded (stopIdx Q h)`:
  `Program.Bounded` constrains `step` on all traces, also those that no
  execution produces.
* `Nodup` in `exhaustive_spec` is optimality in the sense of def:enumerator
  (no full execution is listed twice); completeness and soundness are the two
  directions of the membership `iff`.
* Restricted to plain programs (read and write labels only, `Val = Loc = ℕ`)
  under SC; the paper's class is all effectively given bounded programs, with
  all labels.
* `Program.Bounded n` bounds the traces of every thread identifier in `ℕ`,
  also of identifiers that are not threads of `Q` (`step_none` constrains
  those at the empty trace only); the paper bounds the program's own finite
  family of threads. On Lean inputs this is a stronger hypothesis.
* The final enumeration is TruSt's `exploreC` on the truncation
  `Q.trunc (fun _ => stopIdx Q h)`, not "output the full elements of
  `F^n(∅)`" as in the paper's proof (that filter would need the
  noncomputable `Graph.trace`; on configurations it gives no `Nodup`).
  Optimality comes from `exploreC` (`exploreC_trunc_spec`).
* `exhaustive` is an executable procedure relative to executable
  implementations of all supplied functions and decision instances (here:
  `Q.step`, `Q.mem`). The theorems prove its exact logical specification;
  they do not formalize computability of arbitrary inputs or a machine
  encoding.
-/

namespace Trust

open Program

variable {P : Program}

/-- Dropping the last steps of a derivation by maximal steps (the head of the
list is the last step) leaves a derivation from the same graph. -/
theorem MSteps.exists_drop {τ : List Tid} {G G' : Graph} (h : MSteps P τ G G') (j : ℕ) :
    ∃ G₁, MSteps P (τ.drop j) G G₁ := by
  induction τ generalizing G' j with
  | nil => exact ⟨G, by rw [List.drop_nil]; exact (rfl : G = G)⟩
  | cons t τ ih =>
    cases j with
    | zero => exact ⟨G', h⟩
    | succ j =>
      obtain ⟨G₁, h₁, -⟩ := h
      exact ih h₁ j

/-- If some reachable graph has at least `k` thread events, the layer `k` is
not empty. -/
theorem layerC_ne_nil_of_greach {Q : Program} {H : Graph} (hr : GReach Q SC H) {k : ℕ}
    (hk : k ≤ H.events.card) : layerC Q k ≠ [] := by
  obtain ⟨τ, hτ, hm⟩ := greach_iff_msteps.mp hr
  obtain ⟨G₁, h₁⟩ := hm.exists_drop (τ.length - k)
  have hlen : (τ.drop (τ.length - k)).length = k := by
    rw [List.length_drop]
    omega
  have hcard : G₁.events.card = k := by
    rw [h₁.card, hlen]
    simp [Graph.init]
  have hr₁ : GReach Q SC G₁ := greach_iff_msteps.mpr ⟨_, hlen.trans hcard.symm, h₁⟩
  obtain ⟨c, hc, -⟩ := (mem_layerC_abs Q k G₁).mpr ⟨hr₁, by unfold Graph.size; omega⟩
  exact List.ne_nil_of_mem hc

/-- For a bounded program, some layer of configurations is empty. -/
theorem exists_layerC_nil {Q : Program} (h : ∃ n, Q.Bounded n) :
    ∃ k, (layerC Q k).isEmpty = true := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n * Q.threads.length + 1, ?_⟩
  cases hl : layerC Q (n * Q.threads.length + 1) with
  | nil => rfl
  | cons c l =>
    exfalso
    obtain ⟨hr, hs⟩ := (mem_layerC_abs Q _ c.abs).mp
      ⟨c, by rw [hl]; exact List.mem_cons.mpr (Or.inl rfl), rfl⟩
    obtain ⟨hW, hE, -⟩ := greach_iff.mp hr
    have := hE.card_le hW hn
    unfold Graph.size at hs
    omega

/-- The layer `k` is empty iff `F^{k+1}(∅) = F^k(∅)` (prop:lfp): no
reachable graph has exactly `k` thread events. -/
theorem layerC_eq_nil_iff (Q : Program) (k : ℕ) :
    layerC Q k = [] ↔ (stepF Q SC)^[k + 1] ∅ = (stepF Q SC)^[k] ∅ := by
  rw [← reachUpTo_eq_iterate, ← reachUpTo_eq_iterate]
  constructor
  · intro h
    ext H
    simp only [Set.mem_ofPred_eq, mem_reachUpTo]
    constructor
    swap
    · rintro ⟨hr, hs⟩
      exact ⟨hr, by omega⟩
    rintro ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    by_contra hlt
    obtain ⟨c, hc, -⟩ := (mem_layerC_abs Q k H).mpr ⟨hr, by omega⟩
    rw [h] at hc
    cases hc
  · intro h
    cases hl : layerC Q k with
    | nil => rfl
    | cons c l =>
      exfalso
      obtain ⟨hr, hs⟩ := (mem_layerC_abs Q k c.abs).mp
        ⟨c, by rw [hl]; exact List.mem_cons.mpr (Or.inl rfl), rfl⟩
      have hin : c.abs ∈ {H | H ∈ reachUpTo Q (k + 1)} :=
        (mem_reachUpTo Q _ _).mpr ⟨hr, by omega⟩
      rw [h] at hin
      have := ((mem_reachUpTo Q _ _).mp hin).2
      omega

/-- The stopping index of the search: the least `k` such that no reachable
graph has exactly `k` thread events, i.e. the least `k` with
`F^{k+1}(∅) = F^k(∅)` (`layerC_eq_nil_iff`), the stabilisation index of the
proof of lem:exhaustive. Computed by search: `h` is used only to prove that
the search terminates. It bounds the reachable graphs (`card_lt_stopIdx`); it
is NOT claimed that `Q.Bounded (stopIdx Q h)`. -/
def stopIdx (Q : Program) (h : ∃ n, Q.Bounded n) : ℕ := Nat.find (exists_layerC_nil h)

/-- Every reachable graph has fewer than `stopIdx Q h` thread events. -/
theorem card_lt_stopIdx {Q : Program} (h : ∃ n, Q.Bounded n) {H : Graph}
    (hr : GReach Q SC H) : H.events.card < stopIdx Q h := by
  by_contra hle
  have hne := layerC_ne_nil_of_greach hr (Nat.le_of_not_lt hle)
  have he : (layerC Q (stopIdx Q h)).isEmpty = true := Nat.find_spec (exists_layerC_nil h)
  exact hne (List.isEmpty_iff.mp he)

/-- lem:exhaustive: an enumerator that is given the program and a proof of
its boundedness, and no numeric bound. TruSt's `exploreC` on the truncation
of `Q` by `stopIdx Q h` events per thread. An executable procedure relative
to executable implementations of all supplied functions and decision
instances. The theorem (`exhaustive_spec`) proves its exact logical
specification; it does not formalize computability of arbitrary inputs or a
machine encoding. -/
def exhaustive (Q : Program) (h : ∃ n, Q.Bounded n) : List Graph :=
  exploreC (Q.trunc (fun _ => stopIdx Q h)) (stopIdx Q h)

private theorem cnt_le_card (G : Graph) (t : Tid) : G.cnt t ≤ G.events.card := by
  unfold Graph.cnt
  exact Finset.card_filter_le _ _

/-- lem:exhaustive: `exhaustive` is optimal (`Nodup`, def:enumerator),
complete and sound for `Full(Q)`. -/
theorem exhaustive_spec (Q : Program) (h : ∃ n, Q.Bounded n) :
    (exhaustive Q h).Nodup ∧ ∀ F, F ∈ exhaustive Q h ↔ FullSC Q F := by
  obtain ⟨hnd, hmem⟩ := exploreC_trunc_spec Q (κ := fun _ => stopIdx Q h) (n := stopIdx Q h)
    (fun _ => Nat.le_refl _)
  refine ⟨hnd, fun F => ?_⟩
  unfold exhaustive
  rw [hmem]
  constructor
  · rintro ⟨hW, hE, -, hc, hF⟩
    have hEx : ExecSC Q F := ⟨hW, hE, hc⟩
    have hlt := card_lt_stopIdx h (greach_sc_iff.mpr hEx)
    refine ⟨hEx, (Program.full_iff (P := Q)).mpr fun t ht => ?_⟩
    rcases hF t ht with heq | hnone
    · exact absurd heq (Nat.ne_of_lt (Nat.lt_of_le_of_lt (cnt_le_card F t) hlt))
    · exact hnone
  · rintro ⟨⟨hW, hE, hc⟩, hF⟩
    have hlt := card_lt_stopIdx h (greach_sc_iff.mpr ⟨hW, hE, hc⟩)
    exact ⟨hW, hE, fun t => Nat.le_of_lt (Nat.lt_of_le_of_lt (cnt_le_card F t) hlt), hc,
      fun t ht => Or.inr ((Program.full_iff (P := Q)).mp hF t ht)⟩

/-- For a bound `n`, `exhaustive` lists the same graphs as `exploreC Q n`, up
to order. -/
theorem exhaustive_perm {Q : Program} {n : ℕ} (hn : Q.Bounded n) :
    (exhaustive Q ⟨n, hn⟩).Perm (exploreC Q n) := by
  obtain ⟨hnd₁, hm₁⟩ := exhaustive_spec Q ⟨n, hn⟩
  obtain ⟨hnd₂, hm₂⟩ := exploreC_spec hn
  refine (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun F => ?_
  rw [hm₁, hm₂]
  exact ⟨fun ⟨⟨hW, hE, hc⟩, hF⟩ => ⟨hW, hE, hc, hF⟩, fun ⟨hW, hE, hc, hF⟩ => ⟨⟨hW, hE, hc⟩, hF⟩⟩

/-! ### Runs -/

namespace Examples

set_option linter.hashCommand false

/-- `w+w+rr` is bounded by 2. -/
theorem wwrr_bounded : wwrr.Bounded 2 := by
  intro t u hu
  match t, u, hu with
  | 0, _ :: _, _ => rfl
  | 1, _ :: _, _ => rfl
  | 2, _ :: _ :: _, _ => rfl
  | _ + 3, _, _ => rfl

-- `w+w+rr`: `stopIdx` evaluates to 5
#guard stopIdx wwrr ⟨2, wwrr_bounded⟩ == 5
-- `w+w+rr`: `exhaustive` lists four graphs; the entries themselves are not compared
#guard (exhaustive wwrr ⟨2, wwrr_bounded⟩).length == 4

end Examples

end Trust
