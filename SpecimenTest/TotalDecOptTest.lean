import Specimen
import Specimen.Basalt

/-!
# Which worker a total checker's `DecOpt` runs

A derived checker has a total worker next to its fuelled one (`specimen.emitTotal`).

* Without `specimen.preferTotal`, its `DecOpt` instance runs the fuelled worker, as it does without the
  option, and `decide` (`Decidable`) runs the total one. So a mode with both can answer "inconclusive"
  through `DecOpt` where `decide` is exact: the verdicts of `DecOpt` do not change with
  `specimen.emitTotal`.
* With it (the default), the `DecOpt` instance runs the total worker (`DecOpt.ofTotal`): the verdict is
  `.ok (W.dec ins)` at every fuel and size, never inconclusive. The fuelled worker's own instance is still
  declared, with lower priority, so that nothing finds it.
-/

set_option specimen.autoDeriveDeps true
set_option specimen.emitTotal true

open Lean Meta Elab Command

/-- The instance a `DecOpt` premise resolves to: its name, and whether it is `DecOpt.ofTotal`. -/
def decOptInstanceOf (prop : Expr) : MetaM (Name × Bool) := do
  let inst ← synthInstance (← mkAppM ``DecOpt #[prop])
  let n := inst.getAppFn.constName!
  let v := (← getConstInfo n).value!
  let body ← lambdaTelescope v fun _ b => pure b
  return (n, body.isAppOf ``DecOpt.ofTotal)

/-! ## Without `specimen.preferTotal`: the instance runs the fuelled worker -/

/-! Without Basalt, at `specimen.fuel` -/
namespace TotalDecOptTest.Plain

set_option specimen.emitBasalt false
set_option specimen.preferTotal false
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

-- the instance is the fuelled worker's, not a total one
run_meta do
  let (n, total) ← decOptInstanceOf (mkApp (mkConst ``Sorted) (toExpr [1, 2]))
  if total || n.getString! == "instDecOpt" then throwError "{n} runs the total worker without preferTotal"

end TotalDecOptTest.Plain

/-! With Basalt, at fuel `size + 1` -/
namespace TotalDecOptTest.Fueled

set_option specimen.preferTotal false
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

/-! ## With `specimen.preferTotal`: the instance runs the total worker -/

/-! Without Basalt: `specimen.fuel` no longer matters -/
namespace TotalDecOptTest.PlainTotal

set_option specimen.emitBasalt false
set_option specimen.preferTotal true
set_option specimen.fuel 3

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

-- exact at any fuel, where the fuelled worker is out of it (`Plain`)
#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 0 with | .ok true => true | _ => false
#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 100 with | .ok true => true | _ => false
#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 0]) 0 with | .ok false => true | _ => false
-- and it is `decide`'s answer
#guard (DecOpt.decOpt (Sorted [3, 1]) 0).toOption == some (decide (Sorted [3, 1])) &&
  (DecOpt.decOpt (Sorted [1, 3]) 0).toOption == some (decide (Sorted [1, 3]))

-- the instance a `DecOpt (Sorted l)` lookup finds is the derived one, which runs the total worker: not
-- the generic `[Decidable P] : DecOpt P`, nor the fuelled worker's
run_meta do
  let (n, total) ← decOptInstanceOf (mkApp (mkConst ``Sorted) (toExpr [1, 2]))
  unless total && n.getString! == "instDecOpt" do
    throwError "DecOpt (Sorted l) resolves to {n}, not the total checker's instance"
  unless n.getPrefix.isStr && (Specimen.totalWorkers (← getEnv)).any (·.2.rel == ``Sorted) do
    throwError "no total worker for Sorted"

-- by `rfl`, at a variable list: the verdict is the total worker's, not a `decide` on it
example (l : List Nat) (n : Nat) :
    DecOpt.decOpt (Sorted l) n = DecOpt.decOpt (Sorted l) 0 := rfl

end TotalDecOptTest.PlainTotal

/-! With Basalt, at size 0 -/
namespace TotalDecOptTest.FueledTotal

set_option specimen.preferTotal true
set_option specimen.emitBasalt true

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 0 with | .ok true => true | _ => false
#guard match DecOpt.decOpt (Sorted [8, 7]) 0 with | .ok false => true | _ => false

end TotalDecOptTest.FueledTotal

/-! The option needs `specimen.emitTotal`: without total workers there is no instance to prefer, and the
    fuelled worker answers. -/
namespace TotalDecOptTest.NoTotal

set_option specimen.emitBasalt false
set_option specimen.preferTotal true
set_option specimen.emitTotal false
set_option specimen.fuel 3

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

#guard match DecOpt.decOpt (Sorted [1, 2, 3, 4, 5, 6, 7, 8]) 100 with | .error _ => true | _ => false

run_meta do
  let (_, total) ← decOptInstanceOf (mkApp (mkConst ``Sorted) (toExpr [1, 2]))
  if total then throwError "a total instance without specimen.emitTotal"

end TotalDecOptTest.NoTotal

/-! A checker with no total worker keeps its fuelled instance at the default priority: `preferTotal`
    does not demote what has nothing to prefer. -/
namespace TotalDecOptTest.NoTotalWorker

set_option specimen.preferTotal true

/-- A witness no input determines: no total worker. -/
inductive IsSquare : Nat → Prop where
  | mk (k : Nat) : IsSquare (k * k)

derive_mutual checker (fun n => IsSquare n)

#guard match DecOpt.decOpt (IsSquare 9) 20 with | .ok true => true | _ => false

run_meta do
  let (n, total) ← decOptInstanceOf (mkApp (mkConst ``IsSquare) (mkNatLit 9))
  if total then throwError "IsSquare has no total worker, yet {n} is a total instance"
  let some ci := (← getEnv).find? n | throwError "no {n}"
  -- (the generic `[Decidable P] : DecOpt P` does not apply either: it needs a `Decidable` instance)
  unless n.getString! != "instDecOptOfDecidable" && ci.type.getForallBody.isAppOf ``DecOpt do
    throwError "unexpected instance {n}"

end TotalDecOptTest.NoTotalWorker
