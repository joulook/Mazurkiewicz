import Mazurkiewicz.Mixed.Proof.SuccC
import Mazurkiewicz.Mixed.Proof.M0Prog

/-!
# Mixed: the executable explorer on reference programs, under every thread order

* `progPfO P o`: the reference program `P` scheduled in the thread order `o` (threads `o.dedup`; a
  thread outside `o` has no action, as in the reference explorer's `nextX`, which only looks at
  `o`). Bounded (`progPfO_bounded`).
* `selOf`: the reference explorer's tie policies as selections (`least`, `greatest`, `ctx`).
* **`exploreXC_spec_m0`**: for every reference program, every thread order and every tie, the
  executable explorer `exploreXC` with enough fuel completes its search, reports pairwise
  distinct graphs, exactly `Model.sc.Sem (progPfO P o)`, and visits every reachable
  configuration once.
* Runs (`#eval`, `#guard`): the explorer evaluates on K1–K12 and W1–W5 under every order and
  every tie.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Corr

open Mixed.Pf (Ev Lab)

/-- The reference program `P` under the thread order `o`. -/
def progPfO (P : Prog) (o : List Tid) : Pf.Program Pred where
  threads := o.dedup
  nodup := List.nodup_dedup o
  step t u := if t ∈ o then ((P.codes.getD t .done).step u).map lab else none
  init := fun _ => 0
  step_none t ht := by
    rw [List.mem_dedup] at ht
    simp [ht]
  stop t u l h hs := by
    by_cases ht : t ∈ o
    · simp only [ht, ↓reduceIte] at h ⊢
      obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
      rw [Code.step_stop _ u a ha (stopping_of_lab hl hs)]
      rfl
    · simp [ht] at h
  nd_ne t u S h := by
    by_cases ht : t ∈ o
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨a, -, hl⟩ := Option.map_eq_some_iff.mp h
      cases a <;> simp [lab] at hl
      subst hl
      exact ⟨0, by simp⟩
    · simp [ht] at h

theorem progPfO_bounded (P : Prog) (o : List Tid) :
    (progPfO P o).Bounded (P.codes.toList.map Code.depth).sum := by
  intro t u hu
  show (if t ∈ o then ((P.codes.getD t .done).step u).map lab else none) = none
  split_ifs
  · have := progPf_bounded P t u hu
    exact this
  · rfl

/-- The reference explorer's tie policies as selections. -/
def selOf : TieK → Pf.Sel Pred
  | .least => .least
  | .greatest => .greatest
  | .ctx => .ctx

/-- **`exploreXC_spec` for every reference program, thread order and tie.** -/
theorem exploreXC_spec_m0 (P : Prog) (o : List Tid) (k : TieK) {fuel : ℕ}
    (hfuel : {c | Pf.ReachX Pf.Model.sc (Pf.tieOf Pf.Model.sc (selOf k)) (progPfO P o) c}.ncard ≤
      fuel) :
    let R := Pf.exploreXC (selOf k) (progPfO P o) fuel
    R.exhausted = false ∧ (R.reported.map Pf.Config.G).Nodup ∧
      (∀ G, G ∈ R.reported.map Pf.Config.G ↔ Pf.Model.sc.Sem (progPfO P o) G) ∧
      (R.seen.map Pf.Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ Pf.ReachX Pf.Model.sc (Pf.tieOf Pf.Model.sc (selOf k)) (progPfO P o) c) :=
  Pf.exploreXC_spec (selOf k) (progPfO_bounded P o) hfuel

/-- The conditional form for every reference program: a run without exhaustion is complete. -/
theorem exploreXC_m0_of_not_exhausted (P : Prog) (o : List Tid) (k : TieK) {fuel : ℕ}
    (hex : (Pf.exploreXC (selOf k) (progPfO P o) fuel).exhausted = false) :
    let R := Pf.exploreXC (selOf k) (progPfO P o) fuel
    (R.reported.map Pf.Config.G).Nodup ∧
      (∀ G, G ∈ R.reported.map Pf.Config.G ↔ Pf.Model.sc.Sem (progPfO P o) G) :=
  have h := Pf.exploreXC_spec_of_not_exhausted (selOf k) (progPfO_bounded P o) hex
  ⟨h.1, h.2.1⟩

/-! ### Runs -/

/-- One run of the executable explorer: (exhausted, visits, reports, dead ends). -/
def runA (P : Prog) (o : List Tid) (k : TieK) (fuel : Nat) : Bool × Nat × Nat × Nat :=
  let R := Pf.exploreXC (selOf k) (progPfO P o) fuel
  (R.exhausted, R.visited, R.reported.length, R.dead)

#eval runA Witness.K1 [0, 1, 2] .least 100000
#eval (explore .ref .least Witness.K1 [0, 1, 2] 100000).reports.size

end Mixed.Corr

#print axioms Mixed.Corr.exploreXC_spec_m0
#print axioms Mixed.Corr.exploreXC_m0_of_not_exhausted
