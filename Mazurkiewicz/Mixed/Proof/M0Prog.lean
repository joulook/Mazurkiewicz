import Mazurkiewicz.Mixed.Proof.M0Corr
import Mazurkiewicz.Mixed.Proof.GetNext
import Mazurkiewicz.Mixed.Proof.ExploreX

/-!
# Mixed: reference programs as proof-level programs (first step of the correspondence)

The steps of the successor correspondence with the reference explorer: (1) program and
configuration translation with init, traces and boundedness; (2) consistency/eligibility and
scheduler equivalence; (3) tie agreement; (4) deletion/guard/construction equivalence; (5) `succs`
membership iff `StepX`; (6) the DFS/fuel transfer.

This file proves the **program part of (1)**:

* `progPf P`: the reference program `P` (codes indexed by thread) as a `Pf.Program Pred`: threads
  `0, …, |codes| - 1`, `step t u = lab <$> Code.step (codes[t]) u`, initial memory `0`; the three
  program obligations (`step_none`, `stop`, `nd_ne`) are proved from `Code.step`.
* `Code.step_none_of_depth` (with the reference explorer's `Code.depth`, `Base.lean`);
  `progPf_bounded`: `progPf P` is `Bounded` by the sum of the code depths, so every reference
  program satisfies the only remaining hypothesis of the `Model.sc` corollaries (`Ties.lean`,
  `ExploreX.lean`).

Not proved here: the configuration/trace part of (1) (that the reference explorer's thread traces of
a graph `g` are `(toPf g).trace` of `progPf P`), and (2)–(6).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed

namespace Code

theorem pick_eq {k0 k1 k : Code} {v : Val} (h : pick k0 k1 v = some k) : k = k0 ∨ k = k1 := by
  unfold pick at h
  split_ifs at h <;> simp_all

/-- No action after `depth` returned values. -/
theorem step_none_of_depth (k : Code) : ∀ u : List (Option Val), k.depth ≤ u.length →
    k.step u = none := by
  induction k with
  | done => intro u _; cases u <;> rfl
  | block => intro u h; cases u with
    | nil => simp [depth] at h
    | cons => rfl
  | error => intro u h; cases u with
    | nil => simp [depth] at h
    | cons => rfl
  | store v k ih => intro u h; cases u with
    | nil => simp [depth] at h
    | cons x tr => simp only [depth, List.length_cons] at h; exact ih tr (by omega)
  | send t v k ih => intro u h; cases u with
    | nil => simp [depth] at h
    | cons x tr => simp only [depth, List.length_cons] at h; exact ih tr (by omega)
  | load k0 k1 ih0 ih1 => intro u h; cases u with
    | nil => simp [depth] at h
    | cons x tr =>
      simp only [depth, List.length_cons] at h
      cases x with
      | none => rfl
      | some v =>
        simp only [step]
        split
        · next k hk => rcases pick_eq hk with rfl | rfl
                       · exact ih0 tr (by omega)
                       · exact ih1 tr (by omega)
        · rfl
  | recvB p k0 k1 ih0 ih1 => intro u h; cases u with
    | nil => simp [depth] at h
    | cons x tr =>
      simp only [depth, List.length_cons] at h
      cases x with
      | none => rfl
      | some v =>
        simp only [step]
        split_ifs
        · split
          · next k hk => rcases pick_eq hk with rfl | rfl
                         · exact ih0 tr (by omega)
                         · exact ih1 tr (by omega)
          · rfl
        · rfl
  | recvNB p kb k0 k1 ihb ih0 ih1 => intro u h; cases u with
    | nil => simp [depth] at h
    | cons x tr =>
      simp only [depth, List.length_cons] at h
      cases x with
      | none => exact ihb tr (by omega)
      | some v =>
        simp only [step]
        split_ifs
        · split
          · next k hk => rcases pick_eq hk with rfl | rfl
                         · exact ih0 tr (by omega)
                         · exact ih1 tr (by omega)
          · rfl
        · rfl
  | choose k0 k1 ih0 ih1 => intro u h; cases u with
    | nil => simp [depth] at h
    | cons x tr =>
      simp only [depth, List.length_cons] at h
      cases x with
      | none => rfl
      | some v =>
        simp only [step]
        split
        · next k hk => rcases pick_eq hk with rfl | rfl
                       · exact ih0 tr (by omega)
                       · exact ih1 tr (by omega)
        · rfl

/-- The actions after which a `⊥` return stops the thread. -/
def Stopping : Act → Prop
  | .block => True
  | .error => True
  | .recvB _ => True
  | _ => False

/-- After a stopping action that returned `⊥`, the thread has no next action. -/
theorem step_stop (k : Code) : ∀ (u : List (Option Val)) (a : Act), k.step u = some a →
    Stopping a → k.step (u ++ [none]) = none := by
  induction k with
  | done => intro u a h; simp [step] at h
  | block => intro u a h _; cases u with
    | nil => rfl
    | cons => simp [step] at h
  | error => intro u a h _; cases u with
    | nil => rfl
    | cons => simp [step] at h
  | store v k ih => intro u a h hs; cases u with
    | nil => simp only [step, Option.some.injEq] at h; subst h; simp [Stopping] at hs
    | cons x tr => exact ih tr a h hs
  | send t v k ih => intro u a h hs; cases u with
    | nil => simp only [step, Option.some.injEq] at h; subst h; simp [Stopping] at hs
    | cons x tr => exact ih tr a h hs
  | load k0 k1 ih0 ih1 => intro u a h hs; cases u with
    | nil => simp only [step, Option.some.injEq] at h; subst h; simp [Stopping] at hs
    | cons x tr =>
      cases x with
      | none => rfl
      | some v =>
        simp only [step, List.cons_append] at h ⊢
        split at h
        · next k hk =>
          try rw [hk]
          rcases pick_eq hk with rfl | rfl
          · exact ih0 tr a h hs
          · exact ih1 tr a h hs
        · cases h
  | recvB p k0 k1 ih0 ih1 => intro u a h hs; cases u with
    | nil => rfl
    | cons x tr =>
      cases x with
      | none => rfl
      | some v =>
        simp only [step, List.cons_append] at h ⊢
        split_ifs at h ⊢
        split at h
        · next k hk =>
          try rw [hk]
          rcases pick_eq hk with rfl | rfl
          · exact ih0 tr a h hs
          · exact ih1 tr a h hs
        · cases h
  | recvNB p kb k0 k1 ihb ih0 ih1 => intro u a h hs; cases u with
    | nil => simp only [step, Option.some.injEq] at h; subst h; simp [Stopping] at hs
    | cons x tr =>
      cases x with
      | none => exact ihb tr a h hs
      | some v =>
        simp only [step, List.cons_append] at h ⊢
        split_ifs at h ⊢
        split at h
        · next k hk =>
          try rw [hk]
          rcases pick_eq hk with rfl | rfl
          · exact ih0 tr a h hs
          · exact ih1 tr a h hs
        · cases h
  | choose k0 k1 ih0 ih1 => intro u a h hs; cases u with
    | nil => simp only [step, Option.some.injEq] at h; subst h; simp [Stopping] at hs
    | cons x tr =>
      cases x with
      | none => simp [step] at h
      | some v =>
        simp only [step, List.cons_append] at h ⊢
        split at h
        · next k hk =>
          try rw [hk]
          rcases pick_eq hk with rfl | rfl
          · exact ih0 tr a h hs
          · exact ih1 tr a h hs
        · cases h

end Code

namespace Corr

open Mixed.Pf (Ev Lab)

theorem stopping_of_lab {a : Act} {l : Must.Lab Pred} (h : lab a = .msg l) (hs : l.Stops) :
    Code.Stopping a := by
  cases a <;> simp [lab] at h <;> subst h <;> simp_all [Must.Lab.Stops, Code.Stopping]

/-- The reference program `P` as a proof-level program (initial memory `0`, a field of the program).
-/
def progPf (P : Prog) : Pf.Program Pred where
  threads := List.range P.codes.size
  nodup := List.nodup_range
  step t u := ((P.codes.getD t .done).step u).map lab
  init := fun _ => 0
  step_none t ht := by
    rw [List.mem_range] at ht
    simp [Array.getD, ht, Code.step]
  stop t u l h hs := by
    obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
    rw [Code.step_stop _ u a ha (stopping_of_lab hl hs)]
    rfl
  nd_ne t u S h := by
    obtain ⟨a, -, hl⟩ := Option.map_eq_some_iff.mp h
    cases a <;> simp [lab] at hl
    subst hl
    exact ⟨0, by simp⟩

/-- **Boundedness**: every reference program is bounded (by the sum of its code depths). -/
theorem progPf_bounded (P : Prog) :
    (progPf P).Bounded (P.codes.toList.map Code.depth).sum := by
  intro t u hu
  show ((P.codes.getD t .done).step u).map lab = none
  rw [Code.step_none_of_depth _ u ?_]
  · rfl
  unfold Array.getD
  split_ifs with ht
  · have hm : P.codes[t] ∈ P.codes.toList := by simp
    exact le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := Code.depth) hm)) hu
  · simp [Code.depth]

/-- `Model.sc` on every reference program, every selection: `reported_iff_sem` with no hypothesis.
-/
theorem sc_reported_iff_sem_m0 (P : Prog) (T : Pf.Sel Pred) {G : Pf.Graph Pred} :
    (∃ c, Pf.ReachX Pf.Model.sc (Pf.tieOf Pf.Model.sc T) (progPf P) c ∧
      Pf.Model.sc.nextP (progPf P) c.G = none ∧ c.G = G) ↔ Pf.Model.sc.Sem (progPf P) G :=
  Pf.sc_reported_iff_sem T (progPf_bounded P)

/-- `exploreX_spec` for `Model.sc` on every reference program, every selection, with enough fuel
(proof-level explorer `exploreX (succX …)`, not the reference explorer's `explore`). -/
theorem exploreX_spec_m0 (P : Prog) (T : Pf.Sel Pred) {fuel : ℕ}
    (hfuel : {c | Pf.ReachX Pf.Model.sc (Pf.tieOf Pf.Model.sc T) (progPf P) c}.ncard ≤ fuel) :
    let R := Pf.exploreX (Pf.succX Pf.Model.sc (Pf.tieOf Pf.Model.sc T) (progPf P)) fuel
    R.exhausted = false ∧ (R.reported.map Pf.Config.G).Nodup ∧
      (∀ G, G ∈ R.reported.map Pf.Config.G ↔ Pf.Model.sc.Sem (progPf P) G) ∧
      (R.seen.map Pf.Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ Pf.ReachX Pf.Model.sc (Pf.tieOf Pf.Model.sc T) (progPf P) c) :=
  Pf.exploreX_spec_sc T (progPf_bounded P) hfuel

end Corr

end Mixed

#print axioms Mixed.Code.step_none_of_depth
#print axioms Mixed.Code.step_stop
#print axioms Mixed.Corr.progPf
#print axioms Mixed.Corr.progPf_bounded
#print axioms Mixed.Corr.sc_reported_iff_sem_m0
#print axioms Mixed.Corr.exploreX_spec_m0
