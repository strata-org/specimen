import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf
import Specimen.Correctness.CheckSoundOf

/-! Soundness for a relation with type parameters. -/

namespace SoundPolyTest
open Basalt Specimen Specimen.Correctness

inductive MC {α β : Type} : α → β → List (α × β) → Prop where
  | here : ∀ k v rest, MC k v ((k, v) :: rest)
  | there : ∀ k v p rest, MC k v rest → MC k v (p :: rest)

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.emitSound true

derive_mutual generator (fun (k : Nat) (m : List (Nat × Bool)) => ∃ v, MC k v m)

/-- info: 'SoundPolyTest.specimen_gen_SoundPolyTest_MC_3__SpecimenTest_Correctness_SoundPolyTest_SoundPolyTest.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_SoundPolyTest_MC_3__SpecimenTest_Correctness_SoundPolyTest_SoundPolyTest.sound

end SoundPolyTest
