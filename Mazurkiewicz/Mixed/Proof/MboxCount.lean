import Mazurkiewicz.Mixed.Proof.MboxExec
import Mazurkiewicz.Mixed.Proof.MboxOracle

/-!
# Mailbox messages: the numbers of terminal graphs of witness programs

For witnesses of `MixWitness.lean` with mailbox messages and of `MboxOracle.lean`: `*_mbox_run`,
the run of `exploreAllC` with the least selection (checked by the kernel, `decide +kernel`), and
`*_mbox_sem`, the number of graphs of the semantics of `Model.all` (`semAll_ncard_of_run`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option profiler true
set_option Elab.async false

namespace Mixed.Pf.MixWitness

/-- The run on `PW3` with mailbox messages: no exhaustion, 1 reported configurations. -/
theorem PW3_mbox_run : (exploreAllC .least (PW3X .mbox).toProgram 4).exhausted = false ∧
    (exploreAllC .least (PW3X .mbox).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW3` with mailbox messages has 1 terminal graphs under `Model.all`. -/
theorem PW3_mbox_sem : {G | Model.all.Sem (PW3X .mbox).toProgram G}.ncard = 1 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW3_mbox_run

/-- The run on `PW1` with mailbox messages: no exhaustion, 1 reported configurations. -/
theorem PW1_mbox_run : (exploreAllC .least (PW1X .mbox).toProgram 5).exhausted = false ∧
    (exploreAllC .least (PW1X .mbox).toProgram 5).reported.length = 1 := by
  decide +kernel

/-- `PW1` with mailbox messages has 1 terminal graphs under `Model.all`. -/
theorem PW1_mbox_sem : {G | Model.all.Sem (PW1X .mbox).toProgram G}.ncard = 1 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW1_mbox_run

/-- The run on `PW7` with mailbox messages: no exhaustion, 2 reported configurations. -/
theorem PW7_mbox_run : (exploreAllC .least (PW7X .mbox).toProgram 6).exhausted = false ∧
    (exploreAllC .least (PW7X .mbox).toProgram 6).reported.length = 2 := by
  decide +kernel

/-- `PW7` with mailbox messages has 2 terminal graphs under `Model.all`. -/
theorem PW7_mbox_sem : {G | Model.all.Sem (PW7X .mbox).toProgram G}.ncard = 2 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW7_mbox_run

/-- The run on `PW4` with mailbox messages: no exhaustion, 1 reported configurations. -/
theorem PW4_mbox_run : (exploreAllC .least (PW4X .mbox).toProgram 4).exhausted = false ∧
    (exploreAllC .least (PW4X .mbox).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW4` with mailbox messages has 1 terminal graphs under `Model.all`. -/
theorem PW4_mbox_sem : {G | Model.all.Sem (PW4X .mbox).toProgram G}.ncard = 1 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW4_mbox_run

/-- The run on `PW9` with mailbox messages: no exhaustion, 1 reported configurations. -/
theorem PW9_mbox_run : (exploreAllC .least (PW9X .mbox).toProgram 6).exhausted = false ∧
    (exploreAllC .least (PW9X .mbox).toProgram 6).reported.length = 1 := by
  decide +kernel

/-- `PW9` with mailbox messages has 1 terminal graphs under `Model.all`. -/
theorem PW9_mbox_sem : {G | Model.all.Sem (PW9X .mbox).toProgram G}.ncard = 1 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW9_mbox_run

/-- The run on `PW2` with mailbox messages: no exhaustion, 2 reported configurations. -/
theorem PW2_mbox_run : (exploreAllC .least (PW2X .mbox).toProgram 7).exhausted = false ∧
    (exploreAllC .least (PW2X .mbox).toProgram 7).reported.length = 2 := by
  decide +kernel

/-- `PW2` with mailbox messages has 2 terminal graphs under `Model.all`. -/
theorem PW2_mbox_sem : {G | Model.all.Sem (PW2X .mbox).toProgram G}.ncard = 2 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW2_mbox_run

/-- The run on `PW12` with mailbox messages: no exhaustion, 1 reported configurations. -/
theorem PW12_mbox_run : (exploreAllC .least (PW12X .mbox).toProgram 7).exhausted = false ∧
    (exploreAllC .least (PW12X .mbox).toProgram 7).reported.length = 1 := by
  decide +kernel

/-- `PW12` with mailbox messages has 1 terminal graphs under `Model.all`. -/
theorem PW12_mbox_sem : {G | Model.all.Sem (PW12X .mbox).toProgram G}.ncard = 1 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW12_mbox_run

/-- The run on `PW10` with mailbox messages: no exhaustion, 2 reported configurations. -/
theorem PW10_mbox_run : (exploreAllC .least (PW10X .mbox).toProgram 10).exhausted = false ∧
    (exploreAllC .least (PW10X .mbox).toProgram 10).reported.length = 2 := by
  decide +kernel

/-- `PW10` with mailbox messages has 2 terminal graphs under `Model.all`. -/
theorem PW10_mbox_sem : {G | Model.all.Sem (PW10X .mbox).toProgram G}.ncard = 2 :=
  semAll_ncard_of_run .least (mkXProgX_bounded _ _ _ _ _ _) PW10_mbox_run

/-- The run on `MW1` with mailbox messages: no exhaustion, 3 reported configurations. -/
theorem MW1_mbox_run : (exploreAllC .least (MboxOracle.MW1X).toProgram 11).exhausted = false ∧
    (exploreAllC .least (MboxOracle.MW1X).toProgram 11).reported.length = 3 := by
  decide +kernel

/-- `MW1` with mailbox messages has 3 terminal graphs under `Model.all`. -/
theorem MW1_mbox_sem : {G | Model.all.Sem (MboxOracle.MW1X).toProgram G}.ncard = 3 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) MW1_mbox_run

/-- The run on `PW5` with mailbox messages: no exhaustion, 3 reported configurations. -/
theorem PW5_mbox_run : (exploreAllC .least (PW5X .mbox).toProgram 13).exhausted = false ∧
    (exploreAllC .least (PW5X .mbox).toProgram 13).reported.length = 3 := by
  decide +kernel

/-- `PW5` with mailbox messages has 3 terminal graphs under `Model.all`. -/
theorem PW5_mbox_sem : {G | Model.all.Sem (PW5X .mbox).toProgram G}.ncard = 3 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW5_mbox_run

/-- The run on `PW11` with mailbox messages: no exhaustion, 3 reported configurations. -/
theorem PW11_mbox_run : (exploreAllC .least (PW11X .mbox).toProgram 13).exhausted = false ∧
    (exploreAllC .least (PW11X .mbox).toProgram 13).reported.length = 3 := by
  decide +kernel

/-- `PW11` with mailbox messages has 3 terminal graphs under `Model.all`. -/
theorem PW11_mbox_sem : {G | Model.all.Sem (PW11X .mbox).toProgram G}.ncard = 3 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW11_mbox_run

/-- The run on `PW8` with mailbox messages: no exhaustion, 3 reported configurations. -/
theorem PW8_mbox_run : (exploreAllC .least (PW8X .mbox).toProgram 13).exhausted = false ∧
    (exploreAllC .least (PW8X .mbox).toProgram 13).reported.length = 3 := by
  decide +kernel

/-- `PW8` with mailbox messages has 3 terminal graphs under `Model.all`. -/
theorem PW8_mbox_sem : {G | Model.all.Sem (PW8X .mbox).toProgram G}.ncard = 3 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW8_mbox_run

/-- The run on `PW13` with mailbox messages: no exhaustion, 3 reported configurations. -/
theorem PW13_mbox_run : (exploreAllC .least (PW13X .mbox).toProgram 14).exhausted = false ∧
    (exploreAllC .least (PW13X .mbox).toProgram 14).reported.length = 3 := by
  decide +kernel

/-- `PW13` with mailbox messages has 3 terminal graphs under `Model.all`. -/
theorem PW13_mbox_sem : {G | Model.all.Sem (PW13X .mbox).toProgram G}.ncard = 3 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW13_mbox_run

/-- The run on `MW3` with mailbox messages: no exhaustion, 2 reported configurations. -/
theorem MW3_mbox_run : (exploreAllC .least (MboxOracle.MW3X).toProgram 12).exhausted = false ∧
    (exploreAllC .least (MboxOracle.MW3X).toProgram 12).reported.length = 2 := by
  decide +kernel

/-- `MW3` with mailbox messages has 2 terminal graphs under `Model.all`. -/
theorem MW3_mbox_sem : {G | Model.all.Sem (MboxOracle.MW3X).toProgram G}.ncard = 2 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) MW3_mbox_run

/-- The run on `MW2` with mailbox messages: no exhaustion, 3 reported configurations. -/
theorem MW2_mbox_run : (exploreAllC .least (MboxOracle.MW2X).toProgram 16).exhausted = false ∧
    (exploreAllC .least (MboxOracle.MW2X).toProgram 16).reported.length = 3 := by
  decide +kernel

/-- `MW2` with mailbox messages has 3 terminal graphs under `Model.all`. -/
theorem MW2_mbox_sem : {G | Model.all.Sem (MboxOracle.MW2X).toProgram G}.ncard = 3 :=
  semAll_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) MW2_mbox_run

end Mixed.Pf.MixWitness
