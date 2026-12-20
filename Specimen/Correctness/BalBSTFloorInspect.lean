import Specimen.Correctness.BalBSTFloorTest

/-! Inspect the generated floors and compare them with the expected node counts. -/

namespace BalBSTTest.Inspect

abbrev perfectFloor := Derived.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived.floor
abbrev avlFloor := Derived.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived.floor

#print Derived.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived.floor.eq_def
#print Derived.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived.floor.eq_def

-- Rows: height, derived perfect, expected perfect, derived AVL, expected AVL.
#eval (List.range 11).map fun h =>
  (h, perfectFloor h, need 0 0 h, avlFloor h, needAVL 0 0 h)

end BalBSTTest.Inspect
