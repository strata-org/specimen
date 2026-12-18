import Plausible.Arbitrary
import Specimen.ArbitrarySizedSuchThat
import Specimen.DeriveConstrainedProducer
import SpecimenTest.CommonDefinitions.FunctionCallInConclusion
import Plausible.Attr
import Specimen.Basalt

-- This file tests what the single-relation commands themselves emit (the Plausible path, their own elaborators).
set_option specimen.legacyDeriveCommands true
set_option specimen.emitBasalt false

/-! Tests for `derive_generator` on inductive relations with function calls in constructor conclusions. -/

open Plausible
open DecOpt

set_option guard_msgs.diff true

inductive square_of' : Nat → _ → Prop where
  | sq : forall x, square_of' x (x * x)

inductive square_of'' : Nat → _ → Prop where
  | sq : forall x, square_of'' x (x, x)

inductive square_of''' : Nat → _ → Prop where
  | sq : forall x, square_of''' x (fun (_ : Unit) => x)

-- The input is a pair, and a pair's one constructor cannot fail to match, so no failure arm is emitted.
#guard_msgs(warning, drop info) in
derive_generator (fun n => ∃ (m : Nat), square_of'' m n)

#guard_msgs(warning, drop info) in
derive_generator (fun n => ∃ (m : Nat), square_of' m n)

/--error: exprToConstructorExpr can only handle free variables, constants, and applications. Attempted to convert: Unit → Nat-/
#guard_msgs(warning, error) in
derive_generator (fun n => ∃ (m : Nat), square_of''' m n)

example : Function.Injective (fun a => a * 1) := fun _ _ h => by exact Nat.add_left_cancel h
