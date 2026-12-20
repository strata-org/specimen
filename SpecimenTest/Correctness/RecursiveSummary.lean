import Specimen.DeriveRecursiveCheck

namespace RecursiveSummaryTest

-- No output argument: the recursive premise is a direct proposition, not an existential.
inductive Even : Nat → Prop where
  | zero : Even 0
  | step (n : Nat) : Even n → Even (n + 2)
derive_recursive_check even from Even outputs [] decreasing 0
#guard (List.range 7).map even == [true, false, true, false, true, false, true]
example (n : Nat) : Even n ↔ even n = true := even.relation_iff n

-- Every witness is larger than n, so the frontend's proposed bound n is insufficient.
-- Rejecting this derivation is required; emitting a false checker would be unsound.
inductive Larger (n : Nat) : Nat → Prop where
  | make (k : Nat) : n < k → k % 2 = 0 → Larger n k
/--
error: cannot prove that the witness bounds and decreasing argument preserve the relation
---
error: recursive equation proof did not close; no checker emitted
-/
#guard_msgs (error, drop info, drop warning) in
derive_recursive_check badBound from Larger outputs [1] decreasing 0

-- An unrestricted same-state recursive branch does not establish a decreasing equation.
inductive Cycle : Nat → Prop where
  | base : Cycle 0
  | loop (n : Nat) : Cycle n → Cycle n
/--
error: cannot prove that the witness bounds and decreasing argument preserve the relation
---
error: recursive equation proof did not close; no checker emitted
-/
#guard_msgs (error, drop info, drop warning) in
derive_recursive_check badRank from Cycle outputs [] decreasing 0

-- The general recursion API also works on nonnumeric state types. Only this example's rank is Nat.
def listProblem : Specimen.RecursiveSummary.Problem (List Bool) where
  rank := List.length
  step xs previous := match xs with
    | [] => True
    | b :: rest => b = true ∧ previous rest
  dec xs previous dp := by
    letI := dp
    cases xs <;> simp only <;> infer_instance

theorem listEquation (xs : List Bool) :
    (∀ b ∈ xs, b = true) ↔ listProblem.step xs
      (fun rest => listProblem.rank rest < listProblem.rank xs ∧ ∀ b ∈ rest, b = true) := by
  cases xs <;> simp [listProblem]

theorem listCorrect (xs : List Bool) :
    (∀ b ∈ xs, b = true) ↔ listProblem.check xs = true :=
  listProblem.correct _ listEquation xs

#guard listProblem.check [true, true] == true
#guard listProblem.check [true, false] == false

end RecursiveSummaryTest
