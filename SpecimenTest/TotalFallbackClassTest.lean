import Specimen

/-!
# Which rejections of a total worker are silent

When Lean rejects every candidate of a total worker, the mode keeps only its fuelled worker. That is silent
(under `specimen.reportTotal` it is reported) when the rejection is a property of the relation: an
unbounded type is searched, so there is no `TotalFor` or `Decidable` instance to find, or there is no
termination argument. Any other first error is a bug in the emitted worker or its proofs, and warns.
`certIndependent` is a different question (would the next candidate certificate fail alike?), and a failing
`rfl` in a law's proof is that but not expected.
-/

open Specimen.DeriveTotal

-- silent
#guard expectedFallback "failed to synthesize\n  Specimen.TotalFor Nat fun x => P x"
#guard expectedFallback "failed to synthesize\n  Decidable (P x)"
#guard expectedFallback "fail to show termination for\n  W.dec"
#guard expectedFallback "failed to prove termination, possible solutions:"
#guard expectedFallback "structural recursion cannot be used"

-- a warning
#guard !expectedFallback "Tactic `rfl` failed: The lhs"
#guard !expectedFallback "Tactic `contradiction` failed"
#guard !expectedFallback "Tactic failed on all goals"
#guard !expectedFallback "Unknown identifier `foo`"
#guard !expectedFallback "Type mismatch\n  x\nhas type\n  Nat"

-- a failing tactic does not depend on the certificate, but is not expected
#guard certIndependent "Tactic `rfl` failed: The lhs" && !expectedFallback "Tactic `rfl` failed: The lhs"
