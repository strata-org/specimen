import SpecimenTest.Correctness.Suite.Feature.ReplayTwoA

/-! # Floors proved apart: the soundness replay without them -/


set_option specimen.replayFloors false in
#specimen_prove_sound

/-- info: false -/
#guard_msgs in
open Lean Elab Command in
run_cmd do
  logInfo m!"{(← getEnv).contains `ReplayTwo.specimen_gen_ReplayTwo_HT_0__SpecimenTest_Correctness_Suite_Feature_ReplayTwoA_ReplayTwo.floorSound}"
