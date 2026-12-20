import Specimen.DeriveRelationSummary
import Specimen.Correctness.BalBSTFloorTest

/-!
Read the existing AVL definition directly and hide argument 3 (the generated tree).
The output is an exact equation describing its constructors, NOT a closed feasibility test:
it still mentions AVL premises for the children. No feasibility formula is supplied here.
-/

namespace AVLInputsSummary

derive_relation_summary possible from BalBSTTest.AVL outputs [3]

#print possible
#check possible.relation_iff

example (lo hi height : Nat) :
    (∃ tree, BalBSTTest.AVL lo hi height tree) ↔ possible lo hi height :=
  possible.relation_iff lo hi height

end AVLInputsSummary
