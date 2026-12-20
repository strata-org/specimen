import Specimen.DeriveRecursiveCheck
import Specimen.Correctness.BalBSTFloorTest

/-!
These checks are generated from the inductive definitions. No tree, pivot formula, node-count
recurrence, or feasibility theorem is supplied. `decreasing 2` selects the height argument.
The command must prove that every constructor witness fits its finite search and that children
have smaller heights before it can emit an exact check.
-/

namespace RecursiveTreeSummary

derive_recursive_check perfect from BalBSTTest.BalBST outputs [3] decreasing 2
derive_recursive_check avl from BalBSTTest.AVL outputs [3] decreasing 2

#guard perfect 0 3 2 == true
#guard perfect 0 2 2 == false
#guard perfect 0 7 3 == true
#guard perfect 0 6 3 == false
#guard avl 0 4 3 == true
#guard avl 0 3 3 == false
#guard avl 10 14 3 == true
#guard avl 10 13 3 == false

#check perfect.correct
#check avl.correct
example (lo hi height : Nat) :
    (∃ tree, BalBSTTest.AVL lo hi height tree) ↔ avl lo hi height = true :=
  avl.relation_iff lo hi height
example (lo hi height : Nat) :
    (∃ tree, BalBSTTest.BalBST lo hi height tree) ↔ perfect lo hi height = true :=
  perfect.relation_iff lo hi height
#print axioms perfect.correct
#print axioms avl.correct

end RecursiveTreeSummary
