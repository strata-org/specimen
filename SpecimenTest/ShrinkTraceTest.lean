import Specimen
import Specimen.Basalt

namespace ShrinkTraceTest
open Specimen Plausible

-- Partial check failures must never turn a candidate into an accepted counterexample.
example : (assessShrink [] (fun _ => .error (.genError "fuel"))).outcome = "inconclusive" := by decide
example : (assessShrink [("h", fun _ => .error (.genError "fuel"))]
    (fun _ => .ok false)).outcome = "inconclusive" := by decide
example : (assessShrink [("h", fun _ => .ok false)]
    (fun _ => .ok false)).outcome = "premise_failed" := by decide
example : (assessShrink [("h", fun _ => .ok false)]
    (fun _ => .ok false)).conclusion = "not_checked" := by decide
example : (assessShrink [("h", fun _ => .ok true)]
    (fun _ => .ok true)).outcome = "pass" := by decide
example : (assessShrink [("h", fun _ => .ok true)]
    (fun _ => .ok false)).outcome = "counterexample" := by decide

#eval show IO Unit from do
  unless smallerShrink (0 : Nat) 9 do throw (IO.userError "Failed to prefer 0 over 9")
  if smallerShrink (9 : Nat) 0 then throw (IO.userError "Accepted a larger representation")
  if smallerShrink (0 : Nat) 0 then throw (IO.userError "Accepted a non-decreasing shrink")
example : takeShrinkCandidates 1 (LazyList.lcons 7 ⟨fun _ => .lnil⟩) = [7] := rfl

-- A bounded trace is optional: enabling it must not alter the witness or the search.
inductive Step : Nat → Nat → Prop where
  | next (n) : Step n (n + 1)
  | lift : Step a b → Step (a + 1) (b + 1)

open Lean Elab Command
syntax (name := assertTrace) "assert_shrink_trace" : command
@[command_elab assertTrace] unsafe def elabAssertTrace : CommandElab := fun _ => do
  let cfg ← `(Specimen.Tactic.sizeConfig| (min := 1, max := 4, tests := 10))
  let prop ← ofExcept (Parser.runParserCategory (← getEnv) `term
    "∀ x y z : Nat, Step x y → Step y z → x = z")
  let first ← Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  let second ← withScope (fun scope => { scope with opts := scope.opts.setBool `specimen.shrinkTrace true }) do
    Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  unless first.counterexample? == second.counterexample? do throwError "Trace changed the witness"
  unless !second.report.shrinkTrace.isEmpty do throwError "Missing shrink root"
  unless second.report.shrinkTrace.length == second.report.shrinkAttempts + 1 do
    throwError "A candidate check was omitted from the trace"
  for node in second.report.shrinkTrace do
    if node.assessment.outcome == "counterexample" then
      unless node.assessment.conclusion == "false" && node.assessment.hypotheses.all (·.2 == "true") do
        throwError "An inconclusive candidate was accepted"

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.testSeed 20261202
assert_shrink_trace

end ShrinkTraceTest
