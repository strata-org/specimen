import Specimen
import Specimen.Basalt

/-!
# Which rejections of a total worker are silent

When Lean rejects every candidate of a total worker, the mode keeps only its fuelled worker. That is silent
(under `specimen.reportTotal` it is reported) when the rejection is a property of the relation: an
unbounded type is searched, so there is no `TotalFor` or `Decidable` instance to find. Any other error is a
bug in the emitted worker or its proofs, and warns. (A relation with no termination argument has no
candidate, so Lean rejects none.) The error classified is the first of the last candidate tried.
`certIndependent` is a different question (would the next candidate certificate fail alike?), and a failing
`rfl` in a law's proof is that but not expected.
-/

open Specimen.DeriveTotal

-- silent
#guard expectedFallback "failed to synthesize\n  Specimen.TotalFor Nat fun x => P x"
#guard expectedFallback "failed to synthesize\n  Decidable (P x)"

-- a warning
#guard !expectedFallback "Tactic `rfl` failed: The lhs"
#guard !expectedFallback "Unknown identifier `foo`"
#guard !expectedFallback "Type mismatch\n  x\nhas type\n  Nat"
#guard !expectedFallback "failed to prove termination: no tactic proves this decrease"

-- a failing tactic does not depend on the certificate, but is not expected
#guard certIndependent "Tactic `rfl` failed: The lhs" && !expectedFallback "Tactic `rfl` failed: The lhs"

/-! ## The warning itself -/

namespace TotalFallbackClassTest

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal true

/-- Its first candidates fail on termination and a later one succeeds. -/
inductive Ev : Nat → Prop where
  | z : Ev 0
  | ss (n : Nat) : Ev n → Ev (.succ (.succ n))

inductive Ev2 : Nat → Prop where
  | z : Ev2 0
  | ss (n : Nat) : Ev2 n → Ev2 (.succ (.succ n))

-- A candidate succeeds: the rejections before it say nothing.
#guard_msgs (warning, error, drop info) in
derive_mutual checker (fun n => Ev n)

#guard decide (Ev 4) && !decide (Ev 3)

-- The law's proof fails in the candidate that passes termination: a warning, though the first
-- candidate's error was another.
/--
warning: specimen.emitTotal: [TotalFallbackClassTest.Ev2[]]: no total workers (Lean rejected every candidate, the last with: specimen.testBreakTotalLaw
a_1 : Nat
⊢ dec a_1 = true ↔ Ev2 a_1)
-/
#guard_msgs (warning, error, drop info) in
set_option specimen.testBreakTotalLaw true in
derive_mutual checker (fun n => Ev2 n)

inductive Mem : Nat → List Nat → Prop where
  | here (x : Nat) (l : List Nat) : Mem x (x :: l)
  | there (x y : Nat) (l : List Nat) : Mem x l → Mem x (y :: l)

/-- Searches the lists with `n` in them, which are infinitely many. -/
inductive InSome : Nat → Prop where
  | mk (n : Nat) (l : List Nat) : Mem n l → InSome n

-- Lean rejects the candidate, and that is expected: silent, ...
#guard_msgs (warning, error, drop info) in
derive_mutual checker (fun n => InSome n)

end TotalFallbackClassTest
