import Specimen
import Specimen.Basalt

/-!
# A premise a total program answers consumes no size

Under `specimen.preferTotal` a generator's call to its own relation in another mode goes to that mode's
total program, if it has one: a check is decided (`DecOpt.decOpt` at `instDecOptOfDecidable`), a value is
drawn by `TotalFor.run`. Neither takes a size, so
- the call has no slot in the size split and does not divide the size (`Split`), and
- a rule whose only calls to its relation are such calls is a base rule, drawn at size 0 (`Base`).
-/

open Lean Elab Command Plausible Specimen

set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option specimen.sizeSplit true
set_option specimen.emitTotal true

namespace SizeFreeTotalsTest

/-! `R x (x + 1)` has the premise `R x x`, a check of its own relation. -/
namespace Base
set_option specimen.preferTotal true
inductive R : Nat → Nat → Prop where
  | base : R 0 0
  | c (x : Nat) : R x x → R x (x + 1)
#guard_msgs(drop info, drop warning) in
derive_mutual checker (fun a b => R a b)
#guard_msgs(drop info, drop warning) in
derive_mutual generator (fun a => ∃ b, R a b)
end Base

/-- The values drawn for `b` at `a = 0`, at size 0, over 60 seeds. -/
def values (gen : Plausible.Gen Nat) : IO (List Nat) := do
  let xs ← Gen.sampleWithSeed 60 (fun _ => gen) 0 11
  return (xs.toList.filterMap id).eraseDups

/-- info: [0, 1] -/
#guard_msgs in
#eval show IO _ from do
  let on ← values (Sampler.toPlausibleGen (BacktrackGenFor.gen (G := Sampler) (P := fun b => Base.R 0 b) 0 0))
  return on.mergeSort

/-! `Q` generates through itself twice (`Q a b`, `Q a c`) and checks itself once (`Q a 0`). -/
namespace SplitOff
set_option specimen.preferTotal false
inductive Q : Nat → Nat → Prop where
  | z : Q 0 0
  | s (a b c : Nat) : Q a b → Q a c → Q a 0 → Q (a + 1) b
#guard_msgs(drop info, drop warning) in
derive_mutual checker (fun a b => Q a b)
#guard_msgs(drop info, drop warning) in
derive_mutual generator (fun a => ∃ b, Q a b)
end SplitOff

namespace Split
set_option specimen.preferTotal true
inductive Q : Nat → Nat → Prop where
  | z : Q 0 0
  | s (a b c : Nat) : Q a b → Q a c → Q a 0 → Q (a + 1) b
#guard_msgs(drop info, drop warning) in
derive_mutual checker (fun a b => Q a b)
#guard_msgs(drop info, drop warning) in
derive_mutual generator (fun a => ∃ b, Q a b)
end Split

/-- The occurrences of the constant `c` in `e`. -/
partial def countConst (c : Name) : Expr → Nat
  | .const n _ => if n == c then 1 else 0
  | .app f a => countConst c f + countConst c a
  | .lam _ t b _ | .forallE _ t b _ => countConst c t + countConst c b
  | .letE _ t v b _ => countConst c t + countConst c v + countConst c b
  | .mdata _ e | .proj _ _ e => countConst c e
  | _ => 0

/-- The slots of the size split the derived generator of `rel` reads. -/
def slots (rel : Name) : CommandElabM Nat := do
  let env ← getEnv
  let ws := (Specimen.derivedWorkers env).filter fun (_, i) => i.rel == rel && i.sort == .Generator
  unless ws.size == 1 do throwError "{ws.size} generators of {rel}"
  let w := ws[0]!.1
  -- a structural worker keeps its body in `w._f`
  let some ci := env.find? (w ++ `_f) <|> env.find? w | throwError "no {w}"
  return countConst ``Specimen.SizeSplit.sizeAt ci.value!

/-- info: without preferTotal 3, with it 2 -/
#guard_msgs in
#eval show CommandElabM Unit from do
  logInfo m!"without preferTotal {← slots ``SplitOff.Q}, with it {← slots ``Split.Q}"

end SizeFreeTotalsTest
