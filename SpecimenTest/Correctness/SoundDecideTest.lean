import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf
import Specimen.Correctness.CheckSoundOf

/-! Soundness where the generator checks an input against a pattern variable by `decide`. -/

namespace SoundDecideTest
open Basalt Specimen Specimen.Correctness

inductive Look : Nat → Nat → List (Nat × Nat) → Prop where
  | here : ∀ e a rest, Look e a ((e, a) :: rest)
  | there : ∀ e a p rest, Look e a rest → Look e a (p :: rest)

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.emitSound true

derive_mutual generator (fun e l => ∃ a, Look e a l)

/-- info: 'SoundDecideTest.specimen_gen_SoundDecideTest_Look_1__SpecimenTest_Correctness_SoundDecideTest_SoundDecideTest.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_SoundDecideTest_Look_1__SpecimenTest_Correctness_SoundDecideTest_SoundDecideTest.sound

end SoundDecideTest
