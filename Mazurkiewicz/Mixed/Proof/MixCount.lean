import Mazurkiewicz.Mixed.Proof.MixExec
import Mazurkiewicz.Mixed.Proof.MixWitness

/-!
# Mixed with ordered messages per model: the numbers of terminal graphs of the witness programs

For each witness of `MixWitness.lean` (each model `asyn`, `p2p`, `cd` of a parametric one):
`*_run`, the run of the executable explorer with the least selection (checked by the kernel,
`decide +kernel`), and `*_sem`, the number of graphs of the semantics of `Model.mix`
(`semMix_ncard_of_run`); for the witnesses with locks, the explorer with exclusive accesses and
the semantics of `mixX` (`*_semE`, `semMixE_ncard_of_run`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option profiler true
set_option Elab.async false

namespace Mixed.Pf.MixWitness

/-- The run on `PW1X .asyn`: no exhaustion, 2 reported configurations. -/
theorem PW1_asyn_run : (exploreMixC .least (PW1X .asyn).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW1X .asyn).toProgram 7).reported.length = 2 := by
  decide +kernel

/-- `PW1X .asyn` has 2 terminal graphs under `Model.mix`. -/
theorem PW1_asyn_sem : {G | Model.mix.Sem (PW1X .asyn).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW1_asyn_run

/-- The run on `PW1X .p2p`: no exhaustion, 1 reported configurations. -/
theorem PW1_p2p_run : (exploreMixC .least (PW1X .p2p).toProgram 5).exhausted = false ∧
    (exploreMixC .least (PW1X .p2p).toProgram 5).reported.length = 1 := by
  decide +kernel

/-- `PW1X .p2p` has 1 terminal graphs under `Model.mix`. -/
theorem PW1_p2p_sem : {G | Model.mix.Sem (PW1X .p2p).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW1_p2p_run

/-- The run on `PW1X .cd`: no exhaustion, 1 reported configurations. -/
theorem PW1_cd_run : (exploreMixC .least (PW1X .cd).toProgram 5).exhausted = false ∧
    (exploreMixC .least (PW1X .cd).toProgram 5).reported.length = 1 := by
  decide +kernel

/-- `PW1X .cd` has 1 terminal graphs under `Model.mix`. -/
theorem PW1_cd_sem : {G | Model.mix.Sem (PW1X .cd).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW1_cd_run

/-- The run on `PW2X .asyn`: no exhaustion, 2 reported configurations. -/
theorem PW2_asyn_run : (exploreMixC .least (PW2X .asyn).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW2X .asyn).toProgram 7).reported.length = 2 := by
  decide +kernel

/-- `PW2X .asyn` has 2 terminal graphs under `Model.mix`. -/
theorem PW2_asyn_sem : {G | Model.mix.Sem (PW2X .asyn).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW2_asyn_run

/-- The run on `PW2X .p2p`: no exhaustion, 2 reported configurations. -/
theorem PW2_p2p_run : (exploreMixC .least (PW2X .p2p).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW2X .p2p).toProgram 7).reported.length = 2 := by
  decide +kernel

/-- `PW2X .p2p` has 2 terminal graphs under `Model.mix`. -/
theorem PW2_p2p_sem : {G | Model.mix.Sem (PW2X .p2p).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW2_p2p_run

/-- The run on `PW2X .cd`: no exhaustion, 2 reported configurations. -/
theorem PW2_cd_run : (exploreMixC .least (PW2X .cd).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW2X .cd).toProgram 7).reported.length = 2 := by
  decide +kernel

/-- `PW2X .cd` has 2 terminal graphs under `Model.mix`. -/
theorem PW2_cd_sem : {G | Model.mix.Sem (PW2X .cd).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW2_cd_run

/-- The run on `PW3X .asyn`: no exhaustion, 1 reported configurations. -/
theorem PW3_asyn_run : (exploreMixC .least (PW3X .asyn).toProgram 4).exhausted = false ∧
    (exploreMixC .least (PW3X .asyn).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW3X .asyn` has 1 terminal graphs under `Model.mix`. -/
theorem PW3_asyn_sem : {G | Model.mix.Sem (PW3X .asyn).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW3_asyn_run

/-- The run on `PW3X .p2p`: no exhaustion, 1 reported configurations. -/
theorem PW3_p2p_run : (exploreMixC .least (PW3X .p2p).toProgram 4).exhausted = false ∧
    (exploreMixC .least (PW3X .p2p).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW3X .p2p` has 1 terminal graphs under `Model.mix`. -/
theorem PW3_p2p_sem : {G | Model.mix.Sem (PW3X .p2p).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW3_p2p_run

/-- The run on `PW3X .cd`: no exhaustion, 1 reported configurations. -/
theorem PW3_cd_run : (exploreMixC .least (PW3X .cd).toProgram 4).exhausted = false ∧
    (exploreMixC .least (PW3X .cd).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW3X .cd` has 1 terminal graphs under `Model.mix`. -/
theorem PW3_cd_sem : {G | Model.mix.Sem (PW3X .cd).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW3_cd_run

/-- The run on `PW4X .asyn`: no exhaustion, 2 reported configurations. -/
theorem PW4_asyn_run : (exploreMixC .least (PW4X .asyn).toProgram 5).exhausted = false ∧
    (exploreMixC .least (PW4X .asyn).toProgram 5).reported.length = 2 := by
  decide +kernel

/-- `PW4X .asyn` has 2 terminal graphs under `Model.mix`. -/
theorem PW4_asyn_sem : {G | Model.mix.Sem (PW4X .asyn).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW4_asyn_run

/-- The run on `PW4X .p2p`: no exhaustion, 1 reported configurations. -/
theorem PW4_p2p_run : (exploreMixC .least (PW4X .p2p).toProgram 4).exhausted = false ∧
    (exploreMixC .least (PW4X .p2p).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW4X .p2p` has 1 terminal graphs under `Model.mix`. -/
theorem PW4_p2p_sem : {G | Model.mix.Sem (PW4X .p2p).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW4_p2p_run

/-- The run on `PW4X .cd`: no exhaustion, 1 reported configurations. -/
theorem PW4_cd_run : (exploreMixC .least (PW4X .cd).toProgram 4).exhausted = false ∧
    (exploreMixC .least (PW4X .cd).toProgram 4).reported.length = 1 := by
  decide +kernel

/-- `PW4X .cd` has 1 terminal graphs under `Model.mix`. -/
theorem PW4_cd_sem : {G | Model.mix.Sem (PW4X .cd).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW4_cd_run

/-- The run on `PW5X .asyn`: no exhaustion, 4 reported configurations. -/
theorem PW5_asyn_run : (exploreMixC .least (PW5X .asyn).toProgram 15).exhausted = false ∧
    (exploreMixC .least (PW5X .asyn).toProgram 15).reported.length = 4 := by
  decide +kernel

/-- `PW5X .asyn` has 4 terminal graphs under `Model.mix`. -/
theorem PW5_asyn_sem : {G | Model.mix.Sem (PW5X .asyn).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW5_asyn_run

/-- The run on `PW5X .p2p`: no exhaustion, 4 reported configurations. -/
theorem PW5_p2p_run : (exploreMixC .least (PW5X .p2p).toProgram 15).exhausted = false ∧
    (exploreMixC .least (PW5X .p2p).toProgram 15).reported.length = 4 := by
  decide +kernel

/-- `PW5X .p2p` has 4 terminal graphs under `Model.mix`. -/
theorem PW5_p2p_sem : {G | Model.mix.Sem (PW5X .p2p).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW5_p2p_run

/-- The run on `PW5X .cd`: no exhaustion, 3 reported configurations. -/
theorem PW5_cd_run : (exploreMixC .least (PW5X .cd).toProgram 13).exhausted = false ∧
    (exploreMixC .least (PW5X .cd).toProgram 13).reported.length = 3 := by
  decide +kernel

/-- `PW5X .cd` has 3 terminal graphs under `Model.mix`. -/
theorem PW5_cd_sem : {G | Model.mix.Sem (PW5X .cd).toProgram G}.ncard = 3 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW5_cd_run

/-- The run on `PW7X .asyn`: no exhaustion, 3 reported configurations. -/
theorem PW7_asyn_run : (exploreMixC .least (PW7X .asyn).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW7X .asyn).toProgram 7).reported.length = 3 := by
  decide +kernel

/-- `PW7X .asyn` has 3 terminal graphs under `Model.mix`. -/
theorem PW7_asyn_sem : {G | Model.mix.Sem (PW7X .asyn).toProgram G}.ncard = 3 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW7_asyn_run

/-- The run on `PW7X .p2p`: no exhaustion, 2 reported configurations. -/
theorem PW7_p2p_run : (exploreMixC .least (PW7X .p2p).toProgram 6).exhausted = false ∧
    (exploreMixC .least (PW7X .p2p).toProgram 6).reported.length = 2 := by
  decide +kernel

/-- `PW7X .p2p` has 2 terminal graphs under `Model.mix`. -/
theorem PW7_p2p_sem : {G | Model.mix.Sem (PW7X .p2p).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW7_p2p_run

/-- The run on `PW7X .cd`: no exhaustion, 2 reported configurations. -/
theorem PW7_cd_run : (exploreMixC .least (PW7X .cd).toProgram 6).exhausted = false ∧
    (exploreMixC .least (PW7X .cd).toProgram 6).reported.length = 2 := by
  decide +kernel

/-- `PW7X .cd` has 2 terminal graphs under `Model.mix`. -/
theorem PW7_cd_sem : {G | Model.mix.Sem (PW7X .cd).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW7_cd_run

/-- The run on `PW8X .asyn`: no exhaustion, 6 reported configurations. -/
theorem PW8_asyn_run : (exploreMixC .least (PW8X .asyn).toProgram 21).exhausted = false ∧
    (exploreMixC .least (PW8X .asyn).toProgram 21).reported.length = 6 := by
  decide +kernel

/-- `PW8X .asyn` has 6 terminal graphs under `Model.mix`. -/
theorem PW8_asyn_sem : {G | Model.mix.Sem (PW8X .asyn).toProgram G}.ncard = 6 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW8_asyn_run

/-- The run on `PW8X .p2p`: no exhaustion, 3 reported configurations. -/
theorem PW8_p2p_run : (exploreMixC .least (PW8X .p2p).toProgram 13).exhausted = false ∧
    (exploreMixC .least (PW8X .p2p).toProgram 13).reported.length = 3 := by
  decide +kernel

/-- `PW8X .p2p` has 3 terminal graphs under `Model.mix`. -/
theorem PW8_p2p_sem : {G | Model.mix.Sem (PW8X .p2p).toProgram G}.ncard = 3 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW8_p2p_run

/-- The run on `PW8X .cd`: no exhaustion, 3 reported configurations. -/
theorem PW8_cd_run : (exploreMixC .least (PW8X .cd).toProgram 13).exhausted = false ∧
    (exploreMixC .least (PW8X .cd).toProgram 13).reported.length = 3 := by
  decide +kernel

/-- `PW8X .cd` has 3 terminal graphs under `Model.mix`. -/
theorem PW8_cd_sem : {G | Model.mix.Sem (PW8X .cd).toProgram G}.ncard = 3 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW8_cd_run

/-- The run on `PW9X .asyn`: no exhaustion, 2 reported configurations. -/
theorem PW9_asyn_run : (exploreMixC .least (PW9X .asyn).toProgram 8).exhausted = false ∧
    (exploreMixC .least (PW9X .asyn).toProgram 8).reported.length = 2 := by
  decide +kernel

/-- `PW9X .asyn` has 2 terminal graphs under `Model.mix`. -/
theorem PW9_asyn_sem : {G | Model.mix.Sem (PW9X .asyn).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW9_asyn_run

/-- The run on `PW9X .p2p`: no exhaustion, 1 reported configurations. -/
theorem PW9_p2p_run : (exploreMixC .least (PW9X .p2p).toProgram 6).exhausted = false ∧
    (exploreMixC .least (PW9X .p2p).toProgram 6).reported.length = 1 := by
  decide +kernel

/-- `PW9X .p2p` has 1 terminal graphs under `Model.mix`. -/
theorem PW9_p2p_sem : {G | Model.mix.Sem (PW9X .p2p).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW9_p2p_run

/-- The run on `PW9X .cd`: no exhaustion, 1 reported configurations. -/
theorem PW9_cd_run : (exploreMixC .least (PW9X .cd).toProgram 6).exhausted = false ∧
    (exploreMixC .least (PW9X .cd).toProgram 6).reported.length = 1 := by
  decide +kernel

/-- `PW9X .cd` has 1 terminal graphs under `Model.mix`. -/
theorem PW9_cd_sem : {G | Model.mix.Sem (PW9X .cd).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW9_cd_run

/-- The run on `PW10X .asyn`: no exhaustion, 3 reported configurations. -/
theorem PW10_asyn_run : (exploreMixC .least (PW10X .asyn).toProgram 11).exhausted = false ∧
    (exploreMixC .least (PW10X .asyn).toProgram 11).reported.length = 3 := by
  decide +kernel

/-- `PW10X .asyn` has 3 terminal graphs under `Model.mix`. -/
theorem PW10_asyn_sem : {G | Model.mix.Sem (PW10X .asyn).toProgram G}.ncard = 3 :=
  semMix_ncard_of_run .least (mkXProgX_bounded _ _ _ _ _ _) PW10_asyn_run

/-- The run on `PW10X .p2p`: no exhaustion, 2 reported configurations. -/
theorem PW10_p2p_run : (exploreMixC .least (PW10X .p2p).toProgram 10).exhausted = false ∧
    (exploreMixC .least (PW10X .p2p).toProgram 10).reported.length = 2 := by
  decide +kernel

/-- `PW10X .p2p` has 2 terminal graphs under `Model.mix`. -/
theorem PW10_p2p_sem : {G | Model.mix.Sem (PW10X .p2p).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (mkXProgX_bounded _ _ _ _ _ _) PW10_p2p_run

/-- The run on `PW10X .cd`: no exhaustion, 2 reported configurations. -/
theorem PW10_cd_run : (exploreMixC .least (PW10X .cd).toProgram 10).exhausted = false ∧
    (exploreMixC .least (PW10X .cd).toProgram 10).reported.length = 2 := by
  decide +kernel

/-- `PW10X .cd` has 2 terminal graphs under `Model.mix`. -/
theorem PW10_cd_sem : {G | Model.mix.Sem (PW10X .cd).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (mkXProgX_bounded _ _ _ _ _ _) PW10_cd_run

/-- The run on `PW11X .asyn`: no exhaustion, 4 reported configurations. -/
theorem PW11_asyn_run : (exploreMixC .least (PW11X .asyn).toProgram 14).exhausted = false ∧
    (exploreMixC .least (PW11X .asyn).toProgram 14).reported.length = 4 := by
  decide +kernel

/-- `PW11X .asyn` has 4 terminal graphs under `Model.mix`. -/
theorem PW11_asyn_sem : {G | Model.mix.Sem (PW11X .asyn).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW11_asyn_run

/-- The run on `PW11X .p2p`: no exhaustion, 4 reported configurations. -/
theorem PW11_p2p_run : (exploreMixC .least (PW11X .p2p).toProgram 14).exhausted = false ∧
    (exploreMixC .least (PW11X .p2p).toProgram 14).reported.length = 4 := by
  decide +kernel

/-- `PW11X .p2p` has 4 terminal graphs under `Model.mix`. -/
theorem PW11_p2p_sem : {G | Model.mix.Sem (PW11X .p2p).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW11_p2p_run

/-- The run on `PW11X .cd`: no exhaustion, 4 reported configurations. -/
theorem PW11_cd_run : (exploreMixC .least (PW11X .cd).toProgram 14).exhausted = false ∧
    (exploreMixC .least (PW11X .cd).toProgram 14).reported.length = 4 := by
  decide +kernel

/-- `PW11X .cd` has 4 terminal graphs under `Model.mix`. -/
theorem PW11_cd_sem : {G | Model.mix.Sem (PW11X .cd).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW11_cd_run

/-- The run on `PW12X .asyn`: no exhaustion, 2 reported configurations. -/
theorem PW12_asyn_run : (exploreMixC .least (PW12X .asyn).toProgram 9).exhausted = false ∧
    (exploreMixC .least (PW12X .asyn).toProgram 9).reported.length = 2 := by
  decide +kernel

/-- `PW12X .asyn` has 2 terminal graphs under `Model.mix`. -/
theorem PW12_asyn_sem : {G | Model.mix.Sem (PW12X .asyn).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW12_asyn_run

/-- The run on `PW12X .p2p`: no exhaustion, 2 reported configurations. -/
theorem PW12_p2p_run : (exploreMixC .least (PW12X .p2p).toProgram 9).exhausted = false ∧
    (exploreMixC .least (PW12X .p2p).toProgram 9).reported.length = 2 := by
  decide +kernel

/-- `PW12X .p2p` has 2 terminal graphs under `Model.mix`. -/
theorem PW12_p2p_sem : {G | Model.mix.Sem (PW12X .p2p).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW12_p2p_run

/-- The run on `PW12X .cd`: no exhaustion, 1 reported configurations. -/
theorem PW12_cd_run : (exploreMixC .least (PW12X .cd).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW12X .cd).toProgram 7).reported.length = 1 := by
  decide +kernel

/-- `PW12X .cd` has 1 terminal graphs under `Model.mix`. -/
theorem PW12_cd_sem : {G | Model.mix.Sem (PW12X .cd).toProgram G}.ncard = 1 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW12_cd_run

/-- The run on `PW13X .asyn`: no exhaustion, 4 reported configurations. -/
theorem PW13_asyn_run : (exploreMixC .least (PW13X .asyn).toProgram 16).exhausted = false ∧
    (exploreMixC .least (PW13X .asyn).toProgram 16).reported.length = 4 := by
  decide +kernel

/-- `PW13X .asyn` has 4 terminal graphs under `Model.mix`. -/
theorem PW13_asyn_sem : {G | Model.mix.Sem (PW13X .asyn).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW13_asyn_run

/-- The run on `PW13X .p2p`: no exhaustion, 4 reported configurations. -/
theorem PW13_p2p_run : (exploreMixC .least (PW13X .p2p).toProgram 16).exhausted = false ∧
    (exploreMixC .least (PW13X .p2p).toProgram 16).reported.length = 4 := by
  decide +kernel

/-- `PW13X .p2p` has 4 terminal graphs under `Model.mix`. -/
theorem PW13_p2p_sem : {G | Model.mix.Sem (PW13X .p2p).toProgram G}.ncard = 4 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW13_p2p_run

/-- The run on `PW13X .cd`: no exhaustion, 3 reported configurations. -/
theorem PW13_cd_run : (exploreMixC .least (PW13X .cd).toProgram 14).exhausted = false ∧
    (exploreMixC .least (PW13X .cd).toProgram 14).reported.length = 3 := by
  decide +kernel

/-- `PW13X .cd` has 3 terminal graphs under `Model.mix`. -/
theorem PW13_cd_sem : {G | Model.mix.Sem (PW13X .cd).toProgram G}.ncard = 3 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW13_cd_run

/-- The run on `PW6X`: no exhaustion, 2 reported configurations. -/
theorem PW6_run : (exploreMixC .least (PW6X).toProgram 7).exhausted = false ∧
    (exploreMixC .least (PW6X).toProgram 7).reported.length = 2 := by
  decide +kernel

/-- `PW6X` has 2 terminal graphs under `Model.mix`. -/
theorem PW6_sem : {G | Model.mix.Sem (PW6X).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW6_run

/-- The run on `PW14X`: no exhaustion, 2 reported configurations. -/
theorem PW14_run : (exploreMixC .least (PW14X).toProgram 10).exhausted = false ∧
    (exploreMixC .least (PW14X).toProgram 10).reported.length = 2 := by
  decide +kernel

/-- `PW14X` has 2 terminal graphs under `Model.mix`. -/
theorem PW14_sem : {G | Model.mix.Sem (PW14X).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW14_run

/-- The run on `PW15X`: no exhaustion, 2 reported configurations. -/
theorem PW15_run : (exploreMixC .least (PW15X).toProgram 13).exhausted = false ∧
    (exploreMixC .least (PW15X).toProgram 13).reported.length = 2 := by
  decide +kernel

/-- `PW15X` has 2 terminal graphs under `Model.mix`. -/
theorem PW15_sem : {G | Model.mix.Sem (PW15X).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW15_run

/-- The run on `PW16X`: no exhaustion, 2 reported configurations. -/
theorem PW16_run : (exploreMixC .least (PW16X).toProgram 13).exhausted = false ∧
    (exploreMixC .least (PW16X).toProgram 13).reported.length = 2 := by
  decide +kernel

/-- `PW16X` has 2 terminal graphs under `Model.mix`. -/
theorem PW16_sem : {G | Model.mix.Sem (PW16X).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) PW16_run

/-- The run on `OW1X`: no exhaustion, 2 reported configurations. -/
theorem OW1_run : (exploreMixC .least (OW1X).toProgram 4).exhausted = false ∧
    (exploreMixC .least (OW1X).toProgram 4).reported.length = 2 := by
  decide +kernel

/-- `OW1X` has 2 terminal graphs under `Model.mix`. -/
theorem OW1_sem : {G | Model.mix.Sem (OW1X).toProgram G}.ncard = 2 :=
  semMix_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) OW1_run

/-- The run with exclusive accesses on `LW1X .asyn`: no exhaustion, 6 reported configurations. -/
theorem LW1_asyn_run : (exploreMixEC .least (LW1X .asyn) 31).exhausted = false ∧
    (exploreMixEC .least (LW1X .asyn) 31).reported.length = 6 := by
  decide +kernel

/-- `LW1X .asyn` has 6 terminal graphs under `mixX`. -/
theorem LW1_asyn_semE : {G | (mixX (LW1X .asyn)).SemE (LW1X .asyn).toProgram G}.ncard = 6 :=
  semMixE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) LW1_asyn_run

/-- The run with exclusive accesses on `LW1X .p2p`: no exhaustion, 6 reported configurations. -/
theorem LW1_p2p_run : (exploreMixEC .least (LW1X .p2p) 31).exhausted = false ∧
    (exploreMixEC .least (LW1X .p2p) 31).reported.length = 6 := by
  decide +kernel

/-- `LW1X .p2p` has 6 terminal graphs under `mixX`. -/
theorem LW1_p2p_semE : {G | (mixX (LW1X .p2p)).SemE (LW1X .p2p).toProgram G}.ncard = 6 :=
  semMixE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) LW1_p2p_run

/-- The run with exclusive accesses on `LW1X .cd`: no exhaustion, 4 reported configurations. -/
theorem LW1_cd_run : (exploreMixEC .least (LW1X .cd) 25).exhausted = false ∧
    (exploreMixEC .least (LW1X .cd) 25).reported.length = 4 := by
  decide +kernel

/-- `LW1X .cd` has 4 terminal graphs under `mixX`. -/
theorem LW1_cd_semE : {G | (mixX (LW1X .cd)).SemE (LW1X .cd).toProgram G}.ncard = 4 :=
  semMixE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) LW1_cd_run

/-- The run with exclusive accesses on `LW2X .asyn`: no exhaustion, 7 reported configurations. -/
theorem LW2_asyn_run : (exploreMixEC .least (LW2X .asyn) 34).exhausted = false ∧
    (exploreMixEC .least (LW2X .asyn) 34).reported.length = 7 := by
  decide +kernel

/-- `LW2X .asyn` has 7 terminal graphs under `mixX`. -/
theorem LW2_asyn_semE : {G | (mixX (LW2X .asyn)).SemE (LW2X .asyn).toProgram G}.ncard = 7 :=
  semMixE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) LW2_asyn_run

/-- The run with exclusive accesses on `LW2X .p2p`: no exhaustion, 7 reported configurations. -/
theorem LW2_p2p_run : (exploreMixEC .least (LW2X .p2p) 34).exhausted = false ∧
    (exploreMixEC .least (LW2X .p2p) 34).reported.length = 7 := by
  decide +kernel

/-- `LW2X .p2p` has 7 terminal graphs under `mixX`. -/
theorem LW2_p2p_semE : {G | (mixX (LW2X .p2p)).SemE (LW2X .p2p).toProgram G}.ncard = 7 :=
  semMixE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) LW2_p2p_run

/-- The run with exclusive accesses on `LW2X .cd`: no exhaustion, 6 reported configurations. -/
theorem LW2_cd_run : (exploreMixEC .least (LW2X .cd) 32).exhausted = false ∧
    (exploreMixEC .least (LW2X .cd) 32).reported.length = 6 := by
  decide +kernel

/-- `LW2X .cd` has 6 terminal graphs under `mixX`. -/
theorem LW2_cd_semE : {G | (mixX (LW2X .cd)).SemE (LW2X .cd).toProgram G}.ncard = 6 :=
  semMixE_ncard_of_run .least (lockSysX_bounded _ _ _ _ _) LW2_cd_run

end Mixed.Pf.MixWitness
