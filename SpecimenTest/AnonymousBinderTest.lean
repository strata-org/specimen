import Specimen
import Specimen.Interp
import Specimen.Basalt
import Plausible

open Plausible Specimen Specimen.Interp

/-!
# Anonymous parameters are variables, not premises

A binder whose name was not written (`(_ : Nat)`) has a hygienic name, as an unnamed premise
(`a = b → …`) does. It is a premise only if its type is a proposition. Three places tell premises from
variables, all through `isPremiseBinder`: the deriver, the `specimen` tactic's goal, and the interpreter's
extraction. Each is tested here.
-/

namespace AnonymousBinderTest

set_option specimen.testSeed 20261216
-- the `specimen` tactic runs on the Plausible path
set_option specimen.emitBasalt false

/-! ## The `specimen` tactic reads `∀ (_ : Nat), …` -/

inductive Even : Nat → Prop where
  | zero : Even 0
  | succ_succ : Even n → Even n.succ.succ

-- The first binder is anonymous and does not occur in the rest, so it is a variable to draw. Read as a
-- premise, it would be a statement about `Nat` to check, and the schedule would fail.
/-- info: 100 tests passed (0 discarded) -/
#guard_msgs (info, drop info, substring := true) in
specimen_test (min := 1, max := 10) (∀ (_ : Nat) (n : Nat), Even n → Even (n + 2))

/-! ## The interpreter's extraction -/

inductive Anon : Nat → Prop where
  | mk (_ : Nat) : Anon 0

derive_relspec Anon

-- `Anon.mk` has two variables, the anonymous `Nat` and the index `0` is linearised into, and one
-- premise, that index's equation. Read as a premise, the anonymous `Nat` would make it two premises.
/-- info: (2, 1) -/
#guard_msgs in
#eval
  match anonRelSpec.ctors with
  | [c] => (c.vars.length, c.hypotheses.length)
  | _ => (0, 0)

end AnonymousBinderTest
