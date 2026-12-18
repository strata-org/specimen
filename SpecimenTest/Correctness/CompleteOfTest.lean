import Specimen
import Specimen.Basalt
import Specimen.Correctness.CompleteOf

namespace CompleteOfTest
open Basalt Specimen Specimen.Correctness

inductive Tree where
  | leaf
  | node (l r : Tree)

inductive WT : Tree → Prop where
  | leaf : WT .leaf
  | node : ∀ l r, WT l → WT r → WT (.node l r)

namespace Div
set_option specimen.emitBasalt true in
set_option specimen.richOutput false in
scoped derive_mutual generator (∃ t, WT t)
end Div

namespace Split
set_option specimen.emitBasalt true in
set_option specimen.sizeSplit true in
set_option specimen.richOutput false in
scoped derive_mutual generator (∃ t, WT t)
end Split

#specimen_complete [Div.specimen_gen_CompleteOfTest_WT_0__SpecimenTest_Correctness_CompleteOfTest_CompleteOfTest_Div for WT outputs [0]]
#specimen_complete [Split.specimen_gen_CompleteOfTest_WT_0__SpecimenTest_Correctness_CompleteOfTest_CompleteOfTest_Split for WT outputs [0]]
#check @Split.specimen_gen_CompleteOfTest_WT_0__SpecimenTest_Correctness_CompleteOfTest_CompleteOfTest_Split.complete
/-- info: 'CompleteOfTest.Split.specimen_gen_CompleteOfTest_WT_0__SpecimenTest_Correctness_CompleteOfTest_CompleteOfTest_Split.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Split.specimen_gen_CompleteOfTest_WT_0__SpecimenTest_Correctness_CompleteOfTest_CompleteOfTest_Split.complete

end CompleteOfTest
