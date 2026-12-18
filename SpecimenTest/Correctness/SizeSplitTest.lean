import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf

/-! `specimen.sizeSplit`: a rule with two recursive calls draws how to split its size. -/

namespace SizeSplitTest

inductive Tree where
  | leaf
  | node (l r : Tree)
  deriving Repr

inductive WT : Tree → Prop where
  | leaf : WT .leaf
  | node : ∀ l r, WT l → WT r → WT (.node l r)

set_option specimen.emitBasalt true in
set_option specimen.emitSound true in
set_option specimen.sizeSplit true in
set_option specimen.richOutput false in
derive_mutual
  generator (∃ t, WT t)

/-- info: 'SizeSplitTest.specimen_gen_SizeSplitTest_WT_0__SpecimenTest_Correctness_SizeSplitTest_SizeSplitTest.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms specimen_gen_SizeSplitTest_WT_0__SpecimenTest_Correctness_SizeSplitTest_SizeSplitTest.sound

end SizeSplitTest

open SizeSplitTest in
#print specimen_gen_SizeSplitTest_WT_0__SpecimenTest_Correctness_SizeSplitTest_SizeSplitTest
