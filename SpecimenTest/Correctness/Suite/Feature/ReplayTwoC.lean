import SpecimenTest.Correctness.Suite.Feature.ReplayTwoB

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.deferSound true
set_option specimen.emitComplete true
set_option specimen.deferComplete true
set_option specimen.completeAllSorts true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true

/-! # Two replays: a second derivation that draws from the first, replayed after it

The second file's replay runs only the second derivation's steps: the first's were replayed in
`ReplayTwoB`, which this file imports. -/

namespace ReplayTwo
inductive Two : Ty → E → E → Prop where
  | mk (t : Ty) (a b : E) : HT a t → HT b (.pair t t) → Two t a b
derive_mutual generator (fun t => ∃ a b, Two t a b)
end ReplayTwo

#specimen_prove_sound
#specimen_prove_all_but []

/-- info: 'ReplayTwo.specimen_gen_ReplayTwo_Two_1_2__SpecimenTest_Correctness_Suite_Feature_ReplayTwoC_ReplayTwo.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReplayTwo.specimen_gen_ReplayTwo_Two_1_2__SpecimenTest_Correctness_Suite_Feature_ReplayTwoC_ReplayTwo.sound

#specimen_audit "ReplayTwo"
