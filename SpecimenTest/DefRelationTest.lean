import Specimen
import Specimen.Basalt

/-! A hypothesis or conclusion stated through a definition that abbreviates a relation is tested as that
relation. -/

namespace DefRelationTest

inductive Below : Nat → Nat → Prop where
  | zero : Below 0 (n + 1)
  | succ : Below m n → Below (m + 1) (n + 1)

def Small (n : Nat) : Prop := Below n 3

open Lean Elab Command
syntax (name := assertVerdict) "assert_verdict " str str : command
@[command_elab assertVerdict] unsafe def elabAssertVerdict : CommandElab := fun stx => do
  let cfg ← `(Specimen.Tactic.sizeConfig| (min := 1, max := 6, tests := 100))
  let prop ← ofExcept (Parser.runParserCategory (← getEnv) `term stx[2].isStrLit?.get!)
  let run ← Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  unless run.verdict == stx[1].isStrLit?.get! do throwError "verdict {run.verdict}: {run.report.message}"

set_option specimen.emitBasalt true
set_option specimen.testSeed 20261202
assert_verdict "pass" "∀ n, Small n → Below n 4"
assert_verdict "counterexample" "∀ n, Small n → Below n 2"
assert_verdict "counterexample" "∀ n, Below n 4 → Small n"

/-! A datatype mentioned only inside an abbreviation gets its instances too. -/

inductive Msg where
  | ping
  | pong (n : Nat)

abbrev Packet := Nat × Msg

structure Net where
  sent : List Packet

inductive Sent : Net → Prop where
  | none : Sent ⟨[]⟩
  | ping : Sent ⟨l⟩ → Sent ⟨(0, .ping) :: l⟩

assert_verdict "counterexample" "∀ w : Net, Sent w → w.sent.length = 0"

end DefRelationTest
