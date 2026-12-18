import Specimen
import Specimen.Basalt
import Specimen.Correctness.FloorOf
import Specimen.Correctness.CompleteOf

/-! Derived floors with soundness, the floor's lower bound, and completeness, all emitted. -/

namespace FloorCompleteTest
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
set_option specimen.emitComplete true

derive_mutual generator (fun τ => ∃ t, HasTy t τ)

example (τ : Ty) (t : Tm) (h : HasTy t τ) :
    ∃ n, ∀ s l, n ≤ s → n ≤ l → Produces (BacktrackGenFor.gen (P := fun t => HasTy t τ) (G := SGen) s l) t :=
  BacktrackGenForComplete.complete t h

/-- info: 'FloorCompleteTest.specimen_gen_FloorCompleteTest_HasTy_0__SpecimenTest_Correctness_FloorCompleteTest_FloorCompleteTest.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_FloorCompleteTest_HasTy_0__SpecimenTest_Correctness_FloorCompleteTest_FloorCompleteTest.complete
/-- info: 'FloorCompleteTest.specimen_gen_FloorCompleteTest_HasTy_0__SpecimenTest_Correctness_FloorCompleteTest_FloorCompleteTest.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_FloorCompleteTest_HasTy_0__SpecimenTest_Correctness_FloorCompleteTest_FloorCompleteTest.floorSound

end FloorCompleteTest
