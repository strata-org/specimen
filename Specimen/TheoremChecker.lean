import Lean.Data.Json
import Specimen.LazyList
import Plausible.Gen
import Specimen.GeneratorCombinators

open Plausible

/-! # Runtime helpers for compiled theorem tests

Small combinators referenced by the code `specimen_test` emits. The test loop and shrink
descent themselves are generated in `Specimen/Tactic.lean`, not defined here.
-/

namespace Specimen

/-- One test of a compiled theorem checker: the inputs satisfied the hypotheses and the conclusion
    held, or failed (with the inputs); or no inputs were found, because a hypothesis refuted the draw,
    a producer or checker ran out of budget (exhausted), or the run aborted. -/
inductive TestOutcome (α : Type) where
  | pass
  | counterexample (a : α)
  | refuted
  | exhausted
  | aborted

/-- A draw of the Plausible harness, classified: a thrown or returned error is a refutation unless
    it is a budget's (`Gen.GenError.isInconclusive`). -/
def TestOutcome.ofPlausible : Except GenError (Except GenError (Bool × α)) → TestOutcome α
  | .ok (.ok (true, _)) => .pass
  | .ok (.ok (false, a)) => .counterexample a
  | .ok (.error e) | .error e => if Gen.GenError.isInconclusive e then .exhausted else .refuted

/-- Results of checking a concrete shrink, with inconclusive checks kept distinct. -/
structure ShrinkAssessment where
  outcome : String
  hypotheses : List (String × String)
  conclusion : String
  deriving Repr, Lean.ToJson

/-- A proposed tuple; checking is delayed until the search actually inspects it. -/
structure ShrinkCandidate (α : Type) where
  value : α
  change : String
  assessment : Thunk ShrinkAssessment

/-- One actually inspected edge in the bounded shrink search. -/
structure ShrinkTraceNode where
  id : Nat
  parent : Option Nat
  change : String
  values : List String
  bytes : Nat
  assessment : ShrinkAssessment
  expanded : Bool := false
  deriving Repr, Lean.ToJson

/-- A failed partial check is unknown, never evidence that a proposition is false. -/
def shrinkCheckStatus : Except GenError Bool → String
  | .ok true => "true"
  | .ok false => "false"
  | .error _ => "unknown"

/-- Check all premises; check the conclusion only for a valid input. -/
def assessShrink (hyps : List (String × (Unit → Except GenError Bool)))
    (conclusion : Unit → Except GenError Bool) : ShrinkAssessment := Id.run do
  let checks := hyps.map fun (label, check) => (label, shrinkCheckStatus (check ()))
  if checks.any (·.2 == "false") then
    return ⟨"premise_failed", checks, "not_checked"⟩
  if checks.any (·.2 == "unknown") then
    return ⟨"inconclusive", checks, "not_checked"⟩
  let c := shrinkCheckStatus (conclusion ())
  return ⟨if c == "false" then "counterexample" else if c == "true" then "pass" else "inconclusive", checks, c⟩

/-- Compare the actual serialized witnesses, with a deterministic tie-break for e.g. 9 → 0. -/
def smallerShrink [Repr α] (a b : α) : Bool :=
  let sa := reprStr a
  let sb := reprStr b
  sa.length < sb.length || (sa.length == sb.length && decide (sa < sb))

/-- Take a bounded prefix without forcing an additional unrecorded candidate. -/
def takeShrinkCandidates (n : Nat) (xs : LazyList α) : List α :=
  match n, xs with
  | 0, _ | _, .lnil => []
  | 1, .lcons x _ => [x]
  | n + 2, .lcons x tail => x :: takeShrinkCandidates (n + 1) tail.get

/-- What a run of the test loop yields. -/
structure TestReport where
  /-- The message shown to the user. -/
  message : String
  /-- Shrinks taken from the first counterexample to the reported one. -/
  shrinks : Nat := 0
  /-- The shrink tree, for the infoview widget. -/
  shrinkTree : List (String × List (String × String × String)) := []
  /-- Every inspected candidate, when specimen.shrinkTrace is enabled. -/
  shrinkTrace : List ShrinkTraceNode := []
  shrinkAttempts : Nat := 0
  shrinkLimitReached : Bool := false
  /-- The counterexample's values, one `repr` per variable; empty for a pass. -/
  counterexample : List String := []
  /-- Tests whose inputs satisfied the hypotheses and the conclusion. -/
  passed : Nat := 0
  /-- Draws a hypothesis refuted. -/
  refuted : Nat := 0
  /-- Draws that ran out of a producer's or checker's budget. -/
  exhausted : Nat := 0
  /-- Draws that aborted. -/
  aborted : Nat := 0
  deriving Inhabited

/-- Returns `true` iff the result is `.ok true`. Used by compiled `validShrinks` functions. -/
def isOkTrue : Except GenError Bool → Bool
  | .ok true => true
  | _ => false

/-- A conclusive false result. An exhausted checker cannot validate a counterexample shrink. -/
def isOkFalse : Except GenError Bool → Bool
  | .ok false => true
  | _ => false

/-- Fair round-robin interleave of multiple lists.
    `interleave [[a,b,c], [1,2], [x,y,z,w]] = [a, 1, x, b, 2, y, c, z, w]` -/
partial def interleave (lists : List (List α)) : List α :=
  let rec go (remaining : List (List α)) (acc : List α) : List α :=
    let step := remaining.filterMap fun
      | [] => none
      | h :: t => some (h, t)
    match step with
    | [] => acc.reverse
    | _ =>
      let heads := step.map Prod.fst
      let tails := step.map Prod.snd
      go tails (heads.reverse ++ acc)
  go lists []

end Specimen
