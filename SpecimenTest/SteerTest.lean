import Specimen
import Specimen.Basalt

/-! `specimen.steer`: walks head for states that meet the theorem's premises. -/

namespace SteerTest

inductive Who where
  | a | b | c
  deriving DecidableEq, Repr

structure Net where
  msgs : List (Who × Nat)
  got : List Who
  deriving Repr

def send (n : Net) (w : Who) : Net := { n with msgs := (w, 0) :: (w, 1) :: n.msgs }
def receive (n : Net) (w : Who) (k : Nat) : Net :=
  { msgs := n.msgs.erase (w, k), got := if n.got.contains w then n.got else w :: n.got }
def has (n : Net) (w : Who) : Bool := n.got.contains w

/-- The message to receive is guessed, then looked up in the list. -/
inductive Step : Net → Net → Prop where
  | send (w : Who) : Step n (send n w)
  | receive (w : Who) (k : Nat) : n.msgs.contains (w, k) = true → Step n (receive n w k)

inductive Reach : Net → Prop where
  | init : Reach ⟨[], []⟩
  | step : Reach n → Step n n' → Reach n'

open Lean Elab Command
syntax (name := assertSteered) "assert_steered " num str : command
@[command_elab assertSteered] unsafe def elabAssertSteered : CommandElab := fun stx => do
  let cfg ← `(Specimen.Tactic.sizeConfig| (min := 5, max := 5, tests := 2000))
  let prop ← ofExcept (Parser.runParserCategory (← getEnv) `term stx[2].isStrLit?.get!)
  let run ← Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  unless run.verdict == "pass" && run.report.passed ≥ stx[1].isNatLit?.get! do
    throwError "verdict {run.verdict}, {run.report.passed} passed: {run.report.message}"

set_option specimen.emitBasalt true
set_option specimen.testSeed 20261204
set_option specimen.walk 4000
set_option specimen.steer true
assert_steered 6 "∀ n : Net, Reach n → n.msgs = [] → n.got.length ≤ 3"
assert_steered 4 "∀ (n : Net) (w : Who), Reach n → n.msgs = [] → has n w = true → n.got.length ≤ 3"

end SteerTest
