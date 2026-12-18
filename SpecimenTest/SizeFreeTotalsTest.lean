import Specimen
import Specimen.Basalt

/-!
# A premise a total program decides consumes no size

`R x (x + 1)` has the premise `R x x`, a check of its own relation in another mode (all inputs), which
has a total checker. Counted as a recursive call, it makes the rule `c` recursive, withheld from the
`size = 0` pool and given a share of the size split, though deciding it takes no size. With
`specimen.sizeFreeTotals` the rule is a base rule: at size 0 the generator can build `x + 1` for
`x = 0`, where without it only the base rule `R 0 0` is available.
-/

open Plausible Specimen

set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option specimen.sizeSplit true
set_option specimen.emitTotal true
set_option specimen.preferTotal true

namespace SizeFreeTotalsTest

namespace Off
set_option specimen.sizeFreeTotals false
inductive R : Nat → Nat → Prop where
  | base : R 0 0
  | c (x : Nat) : R x x → R x (x + 1)
#guard_msgs(drop info, drop warning) in
derive_mutual checker (fun a b => R a b)
#guard_msgs(drop info, drop warning) in
derive_mutual generator (fun a => ∃ b, R a b)
end Off

namespace On
set_option specimen.sizeFreeTotals true
inductive R : Nat → Nat → Prop where
  | base : R 0 0
  | c (x : Nat) : R x x → R x (x + 1)
#guard_msgs(drop info, drop warning) in
derive_mutual checker (fun a b => R a b)
#guard_msgs(drop info, drop warning) in
derive_mutual generator (fun a => ∃ b, R a b)
end On

/-- The values drawn for `b` at `a = 0`, at size 0, over 60 seeds. -/
def values (gen : Plausible.Gen Nat) : IO (List Nat) := do
  let xs ← Gen.sampleWithSeed 60 (fun _ => gen) 0 11
  return (xs.toList.filterMap id).eraseDups

/-- info: ([0], [0, 1]) -/
#guard_msgs in
#eval show IO _ from do
  let off ← values (Sampler.toPlausibleGen (BacktrackGenFor.gen (G := Sampler) (P := fun b => Off.R 0 b) 0 0))
  let on ← values (Sampler.toPlausibleGen (BacktrackGenFor.gen (G := Sampler) (P := fun b => On.R 0 b) 0 0))
  return (off.mergeSort, on.mergeSort)

end SizeFreeTotalsTest
