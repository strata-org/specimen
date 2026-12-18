import Specimen
import Specimen.Basalt

/-!
# Which worker a total checker's `DecOpt` runs

A derived checker has a total worker next to its fuelled one (`specimen.emitTotal`). Its `DecOpt` instance
runs the fuelled worker, as it does without the option, and `decide` (`Decidable`) runs the total one. So a
mode with both can answer "inconclusive" through `DecOpt` where `decide` is exact: the verdicts of
`DecOpt` do not change with `specimen.emitTotal`.
-/

set_option specimen.autoDeriveDeps true
set_option specimen.emitTotal true

/-! ## Without Basalt: the instance runs the worker at `specimen.fuel` -/
namespace TotalDecOptTest.Plain

set_option specimen.fuel 3

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

-- the total worker decides, whatever the length
#guard decide (Sorted [1, 2, 3, 4, 5, 6, 7, 8])
#guard !decide (Sorted [1, 2, 3, 4, 5, 6, 7, 0])
-- the fuelled worker answers within its fuel, and is inconclusive past it, at any size
#guard match DecOpt.decOpt (Sorted [1, 2]) 100 with | .ok true => true | _ => false
#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 100 with | .error _ => true | _ => false

end TotalDecOptTest.Plain

/-! ## With Basalt: the instance runs the worker at fuel `size + 1` -/
namespace TotalDecOptTest.Fueled

set_option specimen.emitBasalt true

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

#guard decide (Sorted [1, 2, 3, 4, 5, 6, 7, 8])
-- at size 0 the fuelled worker is out of fuel, where the total one is exact
#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 0 with | .error _ => true | _ => false
#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 20 with | .ok true => true | _ => false

end TotalDecOptTest.Fueled
