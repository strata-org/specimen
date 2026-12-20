import Specimen
import Specimen.Basalt

/-! Hypotheses `a < b`, `a ≤ b` and `x ∈ l` on variables nothing else fixes, a datatype mentioned
only inside a relation's rules, and premises given names. Each test finds a counterexample, so the hypothesis was generated. -/

set_option specimen.emitBasalt true
set_option specimen.richOutput false

namespace LeafPairsTest

inductive Coin where
  | heads : Coin
  | tails : Coin

structure Purse where
  x : Nat
  y : Nat

def add (w : Purse) : Coin → Purse
  | .heads => { w with x := w.x + 1 }
  | .tails => { w with y := w.y + 1 }

inductive Reach : Purse → Prop where
  | z : Reach { x := 0, y := 0 }
  | s (w : Purse) (c : Coin) : Reach w → Reach (add w c)

inductive Has : List Nat → Nat → Prop where
  | s (l : List Nat) (x : Nat) : x ∈ l → Has l x

inductive HasFixed : Nat → Prop where
  | s (x : Nat) : x ∈ [4, 5] → HasFixed x

/-- Premises given names. -/
inductive Named : Purse → Prop where
  | z : Named { x := 0, y := 0 }
  | s (w : Purse) (c : Coin) (hw : Named w) (hx : w.x < 3) : Named (add w c)

open Lean Elab Command
syntax (name := assertVerdict) "assert_verdict " str str : command
@[command_elab assertVerdict] unsafe def elabAssertVerdict : CommandElab := fun stx => do
  let cfg ← `(Specimen.Tactic.sizeConfig| (min := 1, max := 8, tests := 500))
  let prop ← ofExcept (Parser.runParserCategory (← getEnv) `term stx[2].isStrLit?.get!)
  let run ← Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  unless run.verdict == stx[1].isStrLit?.get! do throwError "verdict {run.verdict}: {run.report.message}"

set_option specimen.testSeed 20261202
assert_verdict "counterexample" "∀ a b : Nat, a < b → a + 1 = b"
assert_verdict "pass" "∀ a b : Nat, a < b → a + 1 ≤ b"
assert_verdict "counterexample" "∀ a b : Nat, a ≤ b → a = b"
assert_verdict "counterexample" "∀ l x, Has l x → x = 0"
assert_verdict "pass" "∀ l x, Has l x → Has (7 :: l) x"
assert_verdict "counterexample" "∀ x, HasFixed x → x = 4"
assert_verdict "pass" "∀ x, HasFixed x → 4 ≤ x"
assert_verdict "counterexample" "∀ w, Reach w → w.x = 0"
assert_verdict "counterexample" "∀ w, Named w → w.x = 0"
assert_verdict "pass" "∀ w, Named w → w.x ≤ 3"
assert_verdict "pass" "∀ (w : Purse) (h : Named w), w.x ≤ 3"

end LeafPairsTest
