import Specimen.Correctness.FloorOf
import SpecimenTest.Correctness.Suite.Prelude

/-!
# A total checker's `DecOpt`, read by the proofs of what calls it

Under `specimen.preferTotal` a checker with a total worker has the `DecOpt` instance that runs it
(`DecOpt.ofTotal`), with the laws of `W.dec_iff`. A generator, an enumerator and a checker that check a premise
through it have their soundness (`W.dec_iff`, by `check_hyps`) and their completeness (`DecOptCompleteAll`,
at every size) proved from it, not from the fuelled checker's laws.
-/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal true
set_option specimen.preferTotal true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true

namespace Suite.TotalChecker

inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | step (n : Nat) : IsEven n → IsEven (n + 2)

/-- `a` is checked, `b` drawn. -/
inductive Both : Nat → Nat → Prop where
  | mk (a b : Nat) : IsEven a → IsEven b → Both a b

/-- The checked premise is negated. -/
inductive Odd : Nat → Prop where
  | mk (a : Nat) : ¬ IsEven a → Odd a

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.completeAllSorts true in
derive_mutual generator (fun a => ∃ b, Both a b),
  checker (fun a b => Both a b),
  checker (fun a => Odd a)

#specimen_audit ""

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- `IsEven`'s checker has a total worker, and so the `DecOpt` that runs it
  let some (w, _) := (Specimen.derivedWorkers env).find? fun (w, i) =>
      i.sort == .Checker && i.rel == ``IsEven && env.contains (w ++ `instDecOpt)
    | throwError "IsEven's checker has no total `DecOpt` instance"
  -- its fuelled worker still has its own laws, and no `instComplete`: that instance is not in force
  unless env.contains (w ++ `checkSound) && env.contains (w ++ `complete) do
    throwError "the fuelled checker lost its laws"
  if env.contains (w ++ `instComplete) then throwError "an `instComplete` for an instance that is not in force"

end Suite.TotalChecker
