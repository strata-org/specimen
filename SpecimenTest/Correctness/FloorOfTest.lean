import Specimen
import Specimen.Basalt
import Specimen.Correctness.FloorOf

/-! `specimen.deriveFloors` with `specimen.emitSound`: the floor derived, used, and proved a lower bound. -/

namespace FloorOfTest
open Basalt Specimen Specimen.Correctness

inductive Ty where
  | nat
  | prod (a b : Ty)

inductive Tm where
  | z
  | s (t : Tm)
  | mk (a b : Tm)

inductive HasTy : Tm → Ty → Prop where
  | z : HasTy .z .nat
  | s : ∀ t, HasTy t .nat → HasTy (.s t) .nat
  | mk : ∀ a b A B, HasTy a A → HasTy b B → HasTy (.mk a b) (.prod A B)

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.emitSound true

derive_mutual generator (fun τ => ∃ t, HasTy t τ)

#check @specimen_gen_FloorOfTest_HasTy_0__SpecimenTest_Correctness_FloorOfTest_FloorOfTest.floorSound
/-- info: 'FloorOfTest.specimen_gen_FloorOfTest_HasTy_0__SpecimenTest_Correctness_FloorOfTest_FloorOfTest.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_FloorOfTest_HasTy_0__SpecimenTest_Correctness_FloorOfTest_FloorOfTest.floorSound
/-- info: 'FloorOfTest.specimen_gen_FloorOfTest_HasTy_0__SpecimenTest_Correctness_FloorOfTest_FloorOfTest.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_FloorOfTest_HasTy_0__SpecimenTest_Correctness_FloorOfTest_FloorOfTest.sound

end FloorOfTest
