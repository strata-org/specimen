----------------------------------------------------------------------------------
-- The `DecOpt` typeclass (adapted from QuickChick)
----------------------------------------------------------------------------------

import Plausible.Gen

open Plausible

/-- The `DecOpt` class encodes partial decidability:
     - It takes a `nat` argument as fuel
     - It fails, if it can't decide (e.g. because it runs out of fuel)
     - It returns `ok true/false` if it can.
     - These are intended to be monotonic, in the
       sense that if they ever return `ok b` for
       some fuel, they will also do so for higher
       fuel values.
-/
class DecOpt (P : Prop) where
  decOpt : Nat → Except GenError Bool

/-- All `Prop`s that have a `Decidable` instance (this includes `DecidableEq`)
    can be automatically given a `DecOpt` instance -/
instance [Decidable P] : DecOpt P where
  decOpt := fun _ => .ok (decide P)

set_option warn.classDefReducibility false in
/-- The `DecOpt` of a premise a total checker decides: its verdict `b`, which `h` says is `P`'s, at every
    fuel. The fuel is ignored, so the answer is never inconclusive. This is the instance a derived checker
    has under `specimen.preferTotal` when it has a total worker `W.dec` (`h` is `W.dec_iff`): its laws,
    that `ok true` means `P`, `ok false` means `¬ P`, and each is the verdict at every fuel when it holds,
    are stated of it in `Specimen.Correctness` (`DecOpt.ofTotal_ok_true` and the `DecOptCompleteAll`
    instances). `h` is only for them: the instance runs `b`. It is not reducible, so that unifying an
    instance with `DecOpt.ofTotal ?b ?h` finds `h` (unfolding it would leave only `b`). -/
def DecOpt.ofTotal {P : Prop} (b : Bool) (_h : b = true ↔ P) : DecOpt P where
  decOpt := fun _ => .ok b


----------------------------------------------------------------------------------
-- Combinators for checkers (adapted from QuickChick sourcecode)
-- https://github.com/QuickChick/QuickChick/blob/master/src/Decidability.v
----------------------------------------------------------------------------------

namespace DecOpt

/-- `checkerBacktrack` takes a list of (thunked) sub-checkers  and returns:
    - `ok true` if *any* sub-checker does so
    - `ok false` if *all* sub-checkers do so
    - `error` otherwise
    (see section 2 of "Computing Correctly with Inductive Relations") -/
def checkerBacktrack (checkers : List (Unit → Except GenError Bool)) : Except GenError Bool :=
  let rec aux (l : List (Unit → Except GenError Bool)) (b : Bool) : Except GenError Bool :=
    let err := .genError "DecOpt.checkerBacktrack failure."
    match l with
    | c :: cs =>
      match c () with
      | .ok true => .ok true
      | .ok false => aux cs b
      | .error _ => aux cs true
    | [] => if b then throw err else .ok false
  aux checkers false

/-- Conjunction lifted to work over `Option Bool`
    (corresponds to the `.&&` infix operator in section 2 of "Computing Correctly with Inductive Relations")

    `false` annihilates conjunction, so an inconclusive left operand must not mask a
    definitely-false right operand: `andOpt (.error _) (.ok false) = .ok false`. This holds
    regardless of what the error meant (out-of-fuel or genuine failure), because the conjunction is
    false on account of `b` alone. Returning `.error` there would report "cannot decide" about a
    proposition we can refute, and `checkerBacktrack` propagates any sub-checker error as
    inconclusive, so the imprecision poisons the enclosing existential fold.

    Both operands are already-evaluated values (see `andOptList`), so inspecting `b` is free. -/
def andOpt (a : Except GenError Bool) (b : Except GenError Bool) : Except GenError Bool :=
  match a with
  | .ok true => b
  | .ok false => .ok false
  | .error e =>
    match b with
    | .ok false => .ok false
    | _ => .error e

/-- Folds an optional conjunction operation `andOpt` over a list of `Except _ Bool`s,
    returning the resultant `Except _ Bool` -/
def andOptList (bs : List (Except GenError Bool)) : Except GenError Bool :=
  List.foldl andOpt (.ok true) bs

/-- Negation lifted to `Except GenError Bool`: flips `ok true ↔ ok false`, propagates errors -/
def negOpt (a : Except GenError Bool) : Except GenError Bool :=
  match a with
  | .ok b => .ok (!b)
  | .error e => .error e

end DecOpt
