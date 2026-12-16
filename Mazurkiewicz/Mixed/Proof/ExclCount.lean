import Mazurkiewicz.Mixed.Proof.ExecE

/-!
# Mixed with exclusive accesses: the numbers of terminal graphs of the witness programs

* `semE_ncard_of_run`: a run of the executable explorer that does not report exhaustion and
  reports `N` configurations shows that the semantics `(scX P).SemE` has exactly `N` graphs
  (`exploreEC_spec_of_not_exhausted`).
* For each witness program `XWi` of `ExclLock.lean`: `XWi_run`, the run with the least selection
  and fuel `100` (checked by the kernel, `decide +kernel`), and `XWi_semE`, the number of graphs
  of its semantics.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000

namespace Mixed.Pf

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-- A run without exhaustion that reports `N` configurations counts the semantics. -/
theorem semE_ncard_of_run (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k) {fuel N : ℕ}
    (h : (exploreEC T P fuel).exhausted = false ∧ (exploreEC T P fuel).reported.length = N) :
    {G | (scX P).SemE P.toProgram G}.ncard = N := by
  classical
  obtain ⟨hnd, -, hsem, -⟩ := exploreEC_spec_of_not_exhausted T hb h.1
  have hset : {G | (scX P).SemE P.toProgram G} =
      (((exploreEC T P fuel).reported.map Config.G).toFinset : Set (Graph Q)) := by
    ext G
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hsem G).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, h.2]

namespace ExclWitness

/-- The run on `XW1`: no exhaustion, 2 reported configurations. -/
theorem XW1_run : (exploreEC .least XW1 100).exhausted = false ∧
    (exploreEC .least XW1 100).reported.length = 2 := by
  decide +kernel

/-- `XW1` has 2 terminal graphs. -/
theorem XW1_semE : {G | (scX XW1).SemE XW1.toProgram G}.ncard = 2 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW1_run

/-- The run on `XW2`: no exhaustion, 6 reported configurations. -/
theorem XW2_run : (exploreEC .least XW2 100).exhausted = false ∧
    (exploreEC .least XW2 100).reported.length = 6 := by
  decide +kernel

/-- `XW2` has 6 terminal graphs. -/
theorem XW2_semE : {G | (scX XW2).SemE XW2.toProgram G}.ncard = 6 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW2_run

/-- The run on `XW3`: no exhaustion, 6 reported configurations. -/
theorem XW3_run : (exploreEC .least XW3 100).exhausted = false ∧
    (exploreEC .least XW3 100).reported.length = 6 := by
  decide +kernel

/-- `XW3` has 6 terminal graphs. -/
theorem XW3_semE : {G | (scX XW3).SemE XW3.toProgram G}.ncard = 6 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW3_run

/-- The run on `XW4`: no exhaustion, 6 reported configurations. -/
theorem XW4_run : (exploreEC .least XW4 100).exhausted = false ∧
    (exploreEC .least XW4 100).reported.length = 6 := by
  decide +kernel

/-- `XW4` has 6 terminal graphs. -/
theorem XW4_semE : {G | (scX XW4).SemE XW4.toProgram G}.ncard = 6 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW4_run

/-- The run on `XW5`: no exhaustion, 2 reported configurations. -/
theorem XW5_run : (exploreEC .least XW5 100).exhausted = false ∧
    (exploreEC .least XW5 100).reported.length = 2 := by
  decide +kernel

/-- `XW5` has 2 terminal graphs. -/
theorem XW5_semE : {G | (scX XW5).SemE XW5.toProgram G}.ncard = 2 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW5_run

/-- The run on `XW6`: no exhaustion, 2 reported configurations. -/
theorem XW6_run : (exploreEC .least XW6 100).exhausted = false ∧
    (exploreEC .least XW6 100).reported.length = 2 := by
  decide +kernel

/-- `XW6` has 2 terminal graphs. -/
theorem XW6_semE : {G | (scX XW6).SemE XW6.toProgram G}.ncard = 2 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW6_run

/-- The run on `XW7`: no exhaustion, 2 reported configurations. -/
theorem XW7_run : (exploreEC .least XW7 100).exhausted = false ∧
    (exploreEC .least XW7 100).reported.length = 2 := by
  decide +kernel

/-- `XW7` has 2 terminal graphs. -/
theorem XW7_semE : {G | (scX XW7).SemE XW7.toProgram G}.ncard = 2 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW7_run

/-- The run on `XW8`: no exhaustion, 4 reported configurations. -/
theorem XW8_run : (exploreEC .least XW8 100).exhausted = false ∧
    (exploreEC .least XW8 100).reported.length = 4 := by
  decide +kernel

/-- `XW8` has 4 terminal graphs. -/
theorem XW8_semE : {G | (scX XW8).SemE XW8.toProgram G}.ncard = 4 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW8_run

/-- The run on `XW9`: no exhaustion, 2 reported configurations. -/
theorem XW9_run : (exploreEC .least XW9 100).exhausted = false ∧
    (exploreEC .least XW9 100).reported.length = 2 := by
  decide +kernel

/-- `XW9` has 2 terminal graphs. -/
theorem XW9_semE : {G | (scX XW9).SemE XW9.toProgram G}.ncard = 2 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW9_run

/-- The run on `XW10`: no exhaustion, 2 reported configurations. -/
theorem XW10_run : (exploreEC .least XW10 100).exhausted = false ∧
    (exploreEC .least XW10 100).reported.length = 2 := by
  decide +kernel

/-- `XW10` has 2 terminal graphs. -/
theorem XW10_semE : {G | (scX XW10).SemE XW10.toProgram G}.ncard = 2 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW10_run

/-- The run on `XW11`: no exhaustion, 1 reported configurations. -/
theorem XW11_run : (exploreEC .least XW11 100).exhausted = false ∧
    (exploreEC .least XW11 100).reported.length = 1 := by
  decide +kernel

/-- `XW11` has 1 terminal graph. -/
theorem XW11_semE : {G | (scX XW11).SemE XW11.toProgram G}.ncard = 1 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW11_run

/-- The run on `XW12`: no exhaustion, 1 reported configurations. -/
theorem XW12_run : (exploreEC .least XW12 100).exhausted = false ∧
    (exploreEC .least XW12 100).reported.length = 1 := by
  decide +kernel

/-- `XW12` has 1 terminal graph. -/
theorem XW12_semE : {G | (scX XW12).SemE XW12.toProgram G}.ncard = 1 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW12_run

/-- The run on `XW13`: no exhaustion, 3 reported configurations. -/
theorem XW13_run : (exploreEC .least XW13 100).exhausted = false ∧
    (exploreEC .least XW13 100).reported.length = 3 := by
  decide +kernel

/-- `XW13` has 3 terminal graphs. -/
theorem XW13_semE : {G | (scX XW13).SemE XW13.toProgram G}.ncard = 3 :=
  semE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) XW13_run

end ExclWitness

end Mixed.Pf

#print axioms Mixed.Pf.semE_ncard_of_run
#print axioms Mixed.Pf.ExclWitness.XW1_run
#print axioms Mixed.Pf.ExclWitness.XW1_semE
#print axioms Mixed.Pf.ExclWitness.XW2_run
#print axioms Mixed.Pf.ExclWitness.XW2_semE
#print axioms Mixed.Pf.ExclWitness.XW3_run
#print axioms Mixed.Pf.ExclWitness.XW3_semE
#print axioms Mixed.Pf.ExclWitness.XW4_run
#print axioms Mixed.Pf.ExclWitness.XW4_semE
#print axioms Mixed.Pf.ExclWitness.XW5_run
#print axioms Mixed.Pf.ExclWitness.XW5_semE
#print axioms Mixed.Pf.ExclWitness.XW6_run
#print axioms Mixed.Pf.ExclWitness.XW6_semE
#print axioms Mixed.Pf.ExclWitness.XW7_run
#print axioms Mixed.Pf.ExclWitness.XW7_semE
#print axioms Mixed.Pf.ExclWitness.XW8_run
#print axioms Mixed.Pf.ExclWitness.XW8_semE
#print axioms Mixed.Pf.ExclWitness.XW9_run
#print axioms Mixed.Pf.ExclWitness.XW9_semE
#print axioms Mixed.Pf.ExclWitness.XW10_run
#print axioms Mixed.Pf.ExclWitness.XW10_semE
#print axioms Mixed.Pf.ExclWitness.XW11_run
#print axioms Mixed.Pf.ExclWitness.XW11_semE
#print axioms Mixed.Pf.ExclWitness.XW12_run
#print axioms Mixed.Pf.ExclWitness.XW12_semE
#print axioms Mixed.Pf.ExclWitness.XW13_run
#print axioms Mixed.Pf.ExclWitness.XW13_semE
