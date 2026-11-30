import SpecimenTest.Correctness.Suite.Prelude

/-! # A checker answers `false` only for a refutation, never for a search that came up empty -/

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

end CheckerRefuteTest
