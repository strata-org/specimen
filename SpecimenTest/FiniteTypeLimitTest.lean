import Specimen
import Specimen.Basalt

/-!
# A finite type is searched in full only if it is small

A value drawn from a finite type is searched through an `AllValues` instance, so a total enumerator or
checker that does it visits every value. `specimen.finiteTypeLimit` (10000 by default) is the most values
such a type may have; a larger one counts as unbounded, as an infinite type does, and the mode gets no
total worker.
-/

open Basalt

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal true

namespace FiniteTypeLimitTest

inductive Color where
  | red | green | blue
  deriving DecidableEq

inductive Px where
  | mk (lit : Bool) (c : Color)
  | none
  deriving DecidableEq

deriving instance Basalt.ArbitrarySized for Color
deriving instance Basalt.ArbitrarySized for Px

inductive NotRed : Px → Prop where
  | mk (b : Bool) (c : Color) : c ≠ .red → NotRed (.mk b c)

inductive NotRed2 : Px → Prop where
  | mk (b : Bool) (c : Color) : c ≠ .red → NotRed2 (.mk b c)

-- `Color` has 3 values: small enough by default, so the enumerator is total
#guard_msgs(drop info) in
derive_mutual enumerator (∃ p, NotRed p)

#guard (Specimen.TotalFor.all (P := (NotRed ·))).length == 4

-- with a limit below 3 (`Color`, the type of the value drawn) the same derivation has no total enumerator,
-- and that is an expected fallback: it is silent (no warning is dropped here)
set_option specimen.finiteTypeLimit 2 in
#guard_msgs(drop info) in
derive_mutual enumerator (∃ p, NotRed2 p)

-- `TotalFor` is over the type of the outputs: `Px`
/-- info: true -/
#guard_msgs in
#eval show Bool from
  have : Specimen.TotalFor (P := (NotRed ·)) := inferInstance
  true

/-- error: failed to synthesize instance of type class
  Specimen.TotalFor Px fun x => NotRed2 x

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs(error, whitespace := lax) in
example : Specimen.TotalFor (P := (NotRed2 ·)) := inferInstance

end FiniteTypeLimitTest
