import Mazurkiewicz.Induction.BarCheck

/-!
# Effective finite reachability and decidable safety of bounded programs

`induction-popl`, `concepts.tex`, prop:lfp (executable form) and
prop:bounded-decidable, for plain programs under SC.

* `layerC Q k`: the configurations reached from the initial one by exactly `k`
  maximal steps (computed with `succC`); `reachC Q m`: those reached by fewer
  than `m` steps; `reachUpTo Q m`: their graphs.
* `mem_reachUpTo`: `reachUpTo Q m` lists exactly the reachable graphs of size
  at most `m`, for every program (bounded or not); `reachUpTo_eq_iterate`:
  it represents `F^m(∅)` (prop:lfp, executable).
* `reachAll Q n = reachUpTo Q (1 + n·|threads|)`; `mem_reachAll`: for `Q`
  bounded by `n` it lists exactly `Reach_SC(Q)` ("finite and computable" of
  prop:bounded-decidable; finiteness itself is `greach_finite_of_bounded`).
* `safeB`, `safeB_iff`, `decSafe`: prop:bounded-decidable, safety is decidable,
  uniformly in a program `Q` and a bound `n` with `Q.Bounded n`.

What is restricted with respect to the paper.

* The model is SC only (no general decidable `cons_M`): the enumeration uses
  maximal steps, which give the reachable graphs under SC
  (`greach_iff_msteps`), not under other models.
* Plain programs: read and write labels only (no choice, send, receive, error,
  blocking or RMW labels). `Val = Loc = ℕ`.
* `Program.Bounded n` bounds the traces of every thread identifier in `ℕ`, not
  only of the threads of `Q`; the paper bounds the program's own threads. For
  a program whose `step` is `none` outside its threads the two agree.
* The sets are lists with repetitions (one copy per derivation, i.e. per
  interleaving), with a membership `iff`; no `Nodup` and no `Finset`
  (`Graph` has no decidable equality). So the reachable graphs are enumerated;
  whether a given graph is reachable is not decided here.
* "Effectively given" is not a hypothesis. `reachUpTo`, `safeB` and `decSafe`
  are executable procedures relative to executable implementations of all
  supplied functions and decision instances (here: `Q.step`, `Q.mem`, `bad` and
  the `DecidablePred` instance of `decSafe`). `mem_reachUpTo`, `mem_reachAll`
  and `safeB_iff` prove their exact logical specifications; they do not
  formalize computability of arbitrary inputs or a machine encoding.
* `Bad` is given as `Graph → Bool` (or with a `DecidablePred` instance); the
  bound `n` is an input and `safeB_iff` needs `Q.Bounded n`. Without it, only
  one direction holds: `Safe Q SC {H | bad H}` implies `safeB Q n bad = true`
  (`safeB_of_safe`); acceptance can fail to give safety, since graphs of size
  above `1 + n·|threads|` are not inspected: it gives safety of the slice of
  reachable graphs of size at most `1 + n·|threads|` only (`safeB_iff_slice`).
-/

namespace Trust

open Program

/-! ### Effective finite reachability (prop:lfp, executable) -/

/-- The configurations reached from the initial one by exactly `k` maximal
steps (one copy per derivation). -/
def layerC (Q : Program) : ℕ → List Config
  | 0 => [Config.init Q.mem]
  | k + 1 => (layerC Q k).flatMap (succC Q)

/-- The configurations reached by fewer than `m` maximal steps. -/
def reachC (Q : Program) (m : ℕ) : List Config := (List.range m).flatMap (layerC Q)

/-- `F^m(∅)` as a list (with repetitions): the reachable graphs of size at most `m`. -/
def reachUpTo (Q : Program) (m : ℕ) : List Graph := (reachC Q m).map Config.abs

/-- `Reach_SC(Q)` as a list (with repetitions), for `Q` bounded by `n`. -/
def reachAll (Q : Program) (n : ℕ) : List Graph := reachUpTo Q (1 + n * Q.threads.length)

theorem layerC_inv (Q : Program) (k : ℕ) :
    ∀ c ∈ layerC Q k, c.Wf ∧ ExecSC Q c.abs ∧ c.abs.size = k + 1 := by
  induction k with
  | zero =>
    intro c hc
    simp only [layerC, List.mem_singleton] at hc
    subst hc
    refine ⟨Config.init_wf _, ?_, ?_⟩
    · rw [Config.init_abs]
      exact execSC_init Q
    · rw [Config.init_abs]
      simp [Graph.size, Graph.init]
  | succ k ih =>
    intro c hc
    obtain ⟨c₀, hc₀, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hW₀, hE₀, hs₀⟩ := ih c₀ hc₀
    obtain ⟨t, hs, hW⟩ := mem_succC hW₀ hE₀ hc
    exact ⟨hW, hs.execSC_right, by rw [hs.size, hs₀]⟩

/-- Every derivation by maximal steps from the initial graph ends in the graph
of a configuration of the layer of its length. -/
private theorem layerC_of_msteps (Q : Program) :
    ∀ (τ : List Tid) (H : Graph), MSteps Q τ (Graph.init Q.mem) H →
      ∃ c ∈ layerC Q τ.length, c.abs = H
  | [], H, h => ⟨Config.init Q.mem, List.mem_singleton_self _, by
      rw [Config.init_abs]
      exact h.symm⟩
  | t :: τ, H, h => by
    obtain ⟨H₁, h₁, hs⟩ := h
    obtain ⟨c₁, hc₁, rfl⟩ := layerC_of_msteps Q τ H₁ h₁
    obtain ⟨c', hc', rfl⟩ := stepC_of_mstep (layerC_inv Q _ c₁ hc₁).1 hs
    exact ⟨c', List.mem_flatMap.mpr ⟨c₁, hc₁, hc'⟩, rfl⟩

theorem mem_layerC_abs (Q : Program) (k : ℕ) (H : Graph) :
    (∃ c ∈ layerC Q k, c.abs = H) ↔ GReach Q SC H ∧ H.size = k + 1 := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨-, hE, hs⟩ := layerC_inv Q k c hc
    exact ⟨greach_sc_iff.mpr hE, hs⟩
  · rintro ⟨hr, hs⟩
    obtain ⟨τ, hτ, hm⟩ := greach_iff_msteps.mp hr
    have hk : τ.length = k := by
      unfold Graph.size at hs
      omega
    exact hk ▸ layerC_of_msteps Q τ H hm

theorem mem_reachC_abs (Q : Program) (m : ℕ) (H : Graph) :
    (∃ c ∈ reachC Q m, c.abs = H) ↔ GReach Q SC H ∧ H.size ≤ m := by
  constructor
  · rintro ⟨c, hc, hcH⟩
    obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hr, hs⟩ := (mem_layerC_abs Q k H).mp ⟨c, hc, hcH⟩
    exact ⟨hr, by rw [List.mem_range] at hk; omega⟩
  · rintro ⟨hr, hs⟩
    have hpos : 1 ≤ H.size := by unfold Graph.size; omega
    obtain ⟨c, hc, hcH⟩ := (mem_layerC_abs Q (H.size - 1) H).mpr ⟨hr, by omega⟩
    exact ⟨c, List.mem_flatMap.mpr ⟨H.size - 1, List.mem_range.mpr (by omega), hc⟩, hcH⟩

theorem mem_reachUpTo (Q : Program) (m : ℕ) (H : Graph) :
    H ∈ reachUpTo Q m ↔ GReach Q SC H ∧ H.size ≤ m := by
  unfold reachUpTo
  rw [List.mem_map]
  exact mem_reachC_abs Q m H

/-- prop:lfp, executable: the list represents `F^m(∅)`. -/
theorem reachUpTo_eq_iterate (Q : Program) (m : ℕ) :
    {H | H ∈ reachUpTo Q m} = (stepF Q SC)^[m] ∅ := by
  rw [stepF_iterate]
  ext H
  exact mem_reachUpTo Q m H

theorem mem_reachAll {Q : Program} {n : ℕ} (hn : Q.Bounded n) (H : Graph) :
    H ∈ reachAll Q n ↔ GReach Q SC H := by
  unfold reachAll
  rw [mem_reachUpTo]
  refine ⟨And.left, fun hr => ⟨hr, ?_⟩⟩
  obtain ⟨hW, hE, -⟩ := greach_iff.mp hr
  have := hE.card_le hW hn
  unfold Graph.size
  omega

/-! ### prop:bounded-decidable (restricted) -/

/-- prop:bounded-decidable: the safety test, on the list `reachAll Q n`.
An executable procedure relative to executable implementations of all supplied
functions and decision instances. The theorem (`safeB_iff`) proves its exact
logical specification; it does not formalize computability of arbitrary inputs
or a machine encoding. -/
def safeB (Q : Program) (n : ℕ) (bad : Graph → Bool) : Bool :=
  (reachAll Q n).all (fun H => !bad H)

/-- What `safeB` decides for every program, bounded or not: no reachable graph
of size at most `1 + n·|threads|` is bad. -/
theorem safeB_iff_slice (Q : Program) (n : ℕ) (bad : Graph → Bool) :
    safeB Q n bad = true ↔
      ∀ H, GReach Q SC H → H.size ≤ 1 + n * Q.threads.length → bad H = false := by
  unfold safeB reachAll
  rw [List.all_eq_true]
  constructor
  · intro h H hr hs
    simpa using h H ((mem_reachUpTo Q _ H).mpr ⟨hr, hs⟩)
  · intro h H hH
    obtain ⟨hr, hs⟩ := (mem_reachUpTo Q _ H).mp hH
    simp [h H hr hs]

/-- The direction of `safeB_iff` that needs no bound: safety implies acceptance. -/
theorem safeB_of_safe {Q : Program} (n : ℕ) {bad : Graph → Bool}
    (h : Safe Q SC {H | bad H = true}) : safeB Q n bad = true := by
  refine (safeB_iff_slice Q n bad).mpr fun H hr _ => ?_
  have := h H hr
  simpa using this

/-- prop:bounded-decidable: for `Q` bounded by `n`, `safeB` decides safety
under SC. Without `hn` only `safeB_of_safe` holds: acceptance gives safety of
the slice of reachable graphs of size at most `1 + n·|threads|`
(`safeB_iff_slice`), since larger graphs are not inspected. -/
theorem safeB_iff {Q : Program} {n : ℕ} (hn : Q.Bounded n) (bad : Graph → Bool) :
    safeB Q n bad = true ↔ Safe Q SC {H | bad H = true} := by
  refine ⟨fun h H hr hb => ?_, safeB_of_safe n⟩
  have hW := greach_iff.mp hr
  have := hW.2.1.card_le hW.1 hn
  have hf := (safeB_iff_slice Q n bad).mp h H hr (by unfold Graph.size; omega)
  rw [Set.mem_ofPred_eq, hf] at hb
  exact Bool.false_ne_true hb

/-- prop:bounded-decidable: safety of a program bounded by `n` under SC is
decidable, for a bad set with a decision instance. An executable procedure
relative to executable implementations of all supplied functions and decision
instances. The theorem (`safeB_iff`) proves its exact logical specification;
it does not formalize computability of arbitrary inputs or a machine encoding. -/
def decSafe {Q : Program} {n : ℕ} (hn : Q.Bounded n) (Bad : Set Graph)
    [DecidablePred (· ∈ Bad)] : Decidable (Safe Q SC Bad) :=
  decidable_of_iff (safeB Q n (fun H => decide (H ∈ Bad)) = true)
    ((safeB_iff hn _).trans (by simp only [decide_eq_true_eq, Set.ofPred_mem_eq]))

/-! ### Runs -/

namespace Examples

set_option linter.hashCommand false

-- `w+w+rr`: the list of graphs of size at most 2 has four entries (the initial
-- graph and one successor per thread); the entries themselves are not compared
#guard (reachUpTo wwrr 2).length == 4
-- in the inspected slice (size at most `1 + 2·3`) no graph has more than four
-- thread events (five events with the initial one) ...
#guard safeB wwrr 2 (fun H => decide (4 < H.events.card))
-- ... and some graph has four thread events. The runs do not prove
-- `wwrr.Bounded 2`; with it, `safeB_iff` extends the first claim to all of `Reach`.
#guard !safeB wwrr 2 (fun H => decide (3 < H.events.card))

end Examples

end Trust
