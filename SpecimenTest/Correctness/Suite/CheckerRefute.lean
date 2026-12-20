import SpecimenTest.Correctness.Suite.Prelude

/-! # A checker answers `false` only for a refutation, never for a search that came up empty

Under `specimen.emitBasalt`. A checker derived without it still reads an exhausted bounded enumeration
of an unconstrained premise as `false`.

The guarantee is relative to the `DecOpt` instances a checker calls: a derived checker trusts the `ok false`
of each one, hand-written or derived in a module built with the flag off. -/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true

namespace CheckerRefuteTest

/-- The root is searched over all of `Nat`. -/
inductive IsSquare : Nat → Prop where
  | mk : ∀ m n, n * n = m → IsSquare m

derive_mutual checker (fun m => IsSquare m)

def verdict (r : Except Plausible.GenError Bool) : String :=
  match r with
  | .ok true => "true"
  | .ok false => "false"
  | .error _ => "inconclusive"

#guard verdict (DecOpt.decOpt (IsSquare 1764) 50) == "true"
#guard verdict (DecOpt.decOpt (IsSquare 1764) 5) == "inconclusive"
#guard verdict (DecOpt.decOpt (IsSquare 1763) 50) == "inconclusive"

/-- The witness is pinned by an equality, so its search is exhaustive. -/
inductive EqOf : Nat → Nat → Prop where
  | mk : ∀ m n, n = m + 1 → n + n = m → EqOf m n

derive_mutual checker (fun m n => EqOf m n)

#guard verdict (DecOpt.decOpt (EqOf 3 4) 5) == "false"

/-- As `EqOf`, with the pinned value a witness the checker searches for: its exhaustive search's `no`
is a refutation, at any size. -/
inductive HalfOf : Nat → Prop where
  | mk : ∀ m n, n = m + 1 → n + n = m → HalfOf m

derive_mutual checker (fun m => HalfOf m)

#guard verdict (DecOpt.decOpt (HalfOf 3) 0) == "false"
#guard verdict (DecOpt.decOpt (HalfOf 3) 50) == "false"

/-! A negated premise over a relation whose witness is found by search. `IsSquare` can answer `true` but
never `false`, so its negation can answer `false` but never `true`: the negation of an inconclusive answer
is inconclusive. -/
inductive NotSquare : Nat → Prop where
  | mk : ∀ m, ¬ IsSquare m → NotSquare m

derive_mutual checker (fun m => NotSquare m)

#guard verdict (DecOpt.decOpt (NotSquare 1764) 50) == "false"
#guard verdict (DecOpt.decOpt (NotSquare 1763) 50) == "inconclusive"

end CheckerRefuteTest
