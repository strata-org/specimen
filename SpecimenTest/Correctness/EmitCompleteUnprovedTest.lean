import Specimen
import Specimen.Basalt
import Specimen.Correctness.CompleteOf

/-!
# A completeness law asked for and not proved

`Bare` has a hand-written generator with no completeness instance, so the completeness proof of a generator
that draws from it has nothing to close the premise with, for a reason outside the relation being derived.
By default that fails the derivation; under `specimen.warnUnprovedLaws` the report is a warning; under
`specimen.admitFailedParts` the part is admitted, with a warning.
-/

namespace EmitCompleteUnprovedTest

open Basalt Specimen.Correctness

inductive Bare : Nat → Prop where
  | mk : ∀ n, 10 ≤ n → Bare n

instance : BacktrackGenFor Nat (fun n => Bare n) where
  gen s _ := do
    let k ← chooseNat 0 s
    pure (10 + k)

inductive UserE : Nat → Prop where
  | mk : ∀ n, Bare n → UserE n

inductive UserW : Nat → Prop where
  | mk : ∀ n, Bare n → UserW n

inductive UserA : Nat → Prop where
  | mk : ∀ n, Bare n → UserA n

set_option specimen.emitBasalt true
set_option specimen.emitComplete true
set_option specimen.richOutput false

/--
error: reach_close: no choice closes
  Produces (BacktrackGenFor.gen (fun a_1 => Bare a_1) iS✝ iS✝) a✝¹
---
error: specimen.emitComplete: EmitCompleteUnprovedTest.specimen_gen_EmitCompleteUnprovedTest_UserE_0__SpecimenTest_Correctness_EmitCompleteUnprovedTest_EmitCompleteUnprovedTest not proved complete: the proof did not close
-/
#guard_msgs (error, warning, drop info, whitespace := lax) in
derive_mutual generator (∃ n, UserE n)

set_option specimen.warnUnprovedLaws true

-- The leaf the proof could not close still logs its own error; only the law's report is a warning.
/--
error: reach_close: no choice closes
  Produces (BacktrackGenFor.gen (fun a_1 => Bare a_1) iS✝ iS✝) a✝¹
---
warning: specimen.emitComplete: EmitCompleteUnprovedTest.specimen_gen_EmitCompleteUnprovedTest_UserW_0__SpecimenTest_Correctness_EmitCompleteUnprovedTest_EmitCompleteUnprovedTest not proved complete: the proof did not close
-/
#guard_msgs (error, warning, drop info, whitespace := lax) in
derive_mutual generator (∃ n, UserW n)

set_option specimen.warnUnprovedLaws false
-- (a part is admitted only where the proof is split into theorems, as `specimen.parallelProofs` does)
set_option specimen.parallelProofs true
set_option specimen.admitFailedParts true

/--
warning: completeness part not proved, admitted: EmitCompleteUnprovedTest.specimen_gen_EmitCompleteUnprovedTest_UserA_0__SpecimenTest_Correctness_EmitCompleteUnprovedTest_EmitCompleteUnprovedTest.complete_case_0_0: reach_close: no choice closes
  Produces (BacktrackGenFor.gen (fun a_1 => Bare a_1) iS✝ iS✝) a✝¹
---
warning: declaration uses `sorry`
-/
#guard_msgs (error, warning, drop info, whitespace := lax) in
derive_mutual generator (∃ n, UserA n)

end EmitCompleteUnprovedTest
