import Specimen
import Specimen.Basalt

/-!
# A check by a total checker is called directly

Under `specimen.preferTotal`, a derived program that checks a premise a total checker decides calls it
directly, `DecOpt.decOpt` at `instDecOptOfDecidable` with no fuel or size to spend, and the check takes no part
of the size split: the split has one slot for each call that spends size, and this is not one. Without
`specimen.preferTotal` the check is called through its `DecOpt` instance with a slot, as before.
-/

open Lean Meta Elab Command

set_option specimen.autoDeriveDeps true
set_option specimen.richOutput false
set_option specimen.emitBasalt true
set_option specimen.sizeSplit true
set_option specimen.emitTotal true

/-- The occurrences of the constant `c` in `e`. -/
partial def countConst (c : Name) : Expr → Nat
  | .const n _ => if n == c then 1 else 0
  | .app f a => countConst c f + countConst c a
  | .lam _ t b _ | .forallE _ t b _ => countConst c t + countConst c b
  | .letE _ t v b _ => countConst c t + countConst c v + countConst c b
  | .mdata _ e | .proj _ _ e => countConst c e
  | _ => 0

/-- The body of the derived worker `w` (a structural worker keeps it in `w._f`). -/
def workerBody (w : Name) : CommandElabM Expr := do
  let env ← getEnv
  let some ci := env.find? (w ++ `_f) <|> env.find? w | throwError "no {w}"
  return ci.value!

/-- The checks of `rel` in `e`, as `DecOpt.decOpt (rel ..) inst n`: whether each is the direct call (`inst` is
`instDecOptOfDecidable`, `n` the literal `0`). -/
partial def checksOf (rel : Name) (e : Expr) : List Bool :=
  let here := if e.isAppOf ``DecOpt.decOpt && e.getAppNumArgs == 3 && (e.getArg! 0).getAppFn.isConstOf rel then
      [(e.getArg! 1).getAppFn.isConstOf ``instDecOptOfDecidable && ((e.getArg! 2).nat?.getD 1 == 0)]
    else []
  here ++ match e with
  | .app f a => checksOf rel f ++ checksOf rel a
  | .lam _ t b _ | .forallE _ t b _ => checksOf rel t ++ checksOf rel b
  | .letE _ t v b _ => checksOf rel t ++ checksOf rel v ++ checksOf rel b
  | .mdata _ e | .proj _ _ e => checksOf rel e
  | _ => []

/-- For the derived worker of `rel` in the given sort: the split's slots (`sizeAt`), its draws, the
divisions of the size, and the checks of `rel` or `callee` that are direct calls, and those that are not. -/
def callShape (rel callee : Name) (sort : Schedules.DeriveSort) :
    CommandElabM (Nat × Nat × Nat × Nat × Nat) := do
  let ws := (Specimen.derivedWorkers (← getEnv)).filter fun (_, i) => i.rel == rel && i.sort == sort
  unless ws.size == 1 do throwError "{ws.size} workers of {rel}"
  let b ← workerBody ws[0]!.1
  let cs := checksOf callee b
  return (countConst ``Specimen.SizeSplit.sizeAt b, countConst ``Specimen.SizeSplit.drawEven b +
    countConst ``Specimen.SizeSplit.draw b, countConst ``Nat.div b, (cs.filter id).length,
    (cs.filter (!·)).length)

namespace TotalDirectCallTest

/- Without the option: the check has a slot, among three, and is called through its instance. -/
namespace Off
set_option specimen.preferTotal false

/-- The relation checks itself in another mode (`Q a 0`) and generates through itself (`Q a b`, `Q a c`). -/
inductive Q : Nat → Nat → Prop where
  | z : Q 0 0
  | s (a b c : Nat) : Q a b → Q a c → Q a 0 → Q (a + 1) b

derive_mutual generator (fun n => ∃ b, Q n b)

#eval show CommandElabM Unit from do
  let (slots, splits, _, direct, indirect) ← callShape ``Q ``Q .Generator
  unless slots == 3 && splits == 1 && direct == 0 && indirect ≥ 1 do
    throwError "preferTotal false: {slots} slots, {splits} splits, {direct} direct, {indirect} through the instance"
end Off

/- With it: two slots, for the two generated calls; the check is direct. -/
namespace On
set_option specimen.preferTotal true

inductive Q : Nat → Nat → Prop where
  | z : Q 0 0
  | s (a b c : Nat) : Q a b → Q a c → Q a 0 → Q (a + 1) b

derive_mutual generator (fun n => ∃ b, Q n b)

#eval show CommandElabM Unit from do
  let (slots, splits, _, direct, indirect) ← callShape ``Q ``Q .Generator
  unless slots == 2 && splits == 1 && direct ≥ 1 && indirect == 0 do
    throwError "preferTotal: {slots} slots, {splits} splits, {direct} direct, {indirect} through the instance"
end On

/- One generated call and the check: the check does not make it two, so there is no split, and the
    call gets the whole size. -/
namespace OneCall
set_option specimen.preferTotal true

inductive Q : Nat → Nat → Prop where
  | z : Q 0 0
  | s (a b : Nat) : Q a b → Q a 0 → Q (a + 1) b

derive_mutual generator (fun n => ∃ b, Q n b)

#eval show CommandElabM Unit from do
  let (slots, splits, _, direct, indirect) ← callShape ``Q ``Q .Generator
  unless slots == 0 && splits == 0 && direct ≥ 1 && indirect == 0 do
    throwError "preferTotal, one call: {slots} slots, {splits} splits, {direct} direct, {indirect} through the instance"
end OneCall

/- A checker whose rule checks the same relation in the checker's own mode (`Q a 0`, a recursive call) and
    another by a total checker (`IsEven`): the second is direct, and the first divides the size by one. -/
namespace Checker
set_option specimen.preferTotal true

inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | step (n : Nat) : IsEven n → IsEven (n + 2)

inductive Both : Nat → Nat → Prop where
  | mk (a b : Nat) : IsEven a → IsEven b → Both a b

derive_mutual checker (fun a b => Both a b)

#eval show CommandElabM Unit from do
  let (_, _, _, direct, indirect) ← callShape ``Both ``IsEven .Checker
  unless direct ≥ 1 && indirect == 0 do throwError "checker: {direct} direct, {indirect} through the instance"
-- the verdict is the total checker's, at any size
#guard match DecOpt.decOpt (Both 4 6) 0 with | .ok true => true | _ => false
#guard match DecOpt.decOpt (Both 4 5) 0 with | .ok false => true | _ => false
end Checker

end TotalDirectCallTest
