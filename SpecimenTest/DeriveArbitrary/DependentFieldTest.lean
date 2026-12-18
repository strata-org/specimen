import Specimen.DeriveArbitrary
import Plausible.Arbitrary
import Specimen.GeneratorCombinators

open Plausible

set_option guard_msgs.diff true

namespace DeriveArbitrary.DependentFieldTest

/-! A constructor whose later field's type mentions an earlier field, with an instance-implicit field
    between them (`mk (n : Nat) [NeZero n] (v : Fin n)`) and without (`Fin (n + 1)`). -/

inductive Bounded where
  | mk (n : Nat) (v : Fin (n + 1))
  deriving Repr

deriving instance Arbitrary for Bounded

#guard_msgs(drop info) in
#eval Arbitrary.runArbitrary (α := Bounded) 5

/-- An instance-implicit field the instance search finds for every `n`. -/
inductive Pos where
  | mk (n : Nat) [NeZero (n + 1)] (v : Fin (n + 1))

deriving instance Arbitrary for Pos

#guard_msgs(drop info) in
#eval Arbitrary.runArbitrary (α := Pos) 5

/-- An implicit field, and a parameter. -/
inductive Tagged (α : Type) where
  | mk {n : Nat} (a : α) (v : Fin (n + 1))
  | leaf

deriving instance Arbitrary for Tagged

#guard_msgs(drop info) in
#eval Arbitrary.runArbitrary (α := Tagged Bool) 5

-- The values drawn satisfy the bound the field's type states.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let mut ok := true
  for seed in [0:20] do
    let xs ← Gen.sampleWithSeed 5 (fun _ => Arbitrary.arbitrary (α := Pos)) 8 seed
    for x in xs do
      match x with
      | some (Pos.mk n v) => ok := ok && v.val < n + 1
      | none => pure ()
    ok := ok && (xs.filterMap id).size > 0
  return ok

end DeriveArbitrary.DependentFieldTest
