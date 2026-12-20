import Specimen.SummaryTransfers
import Specimen.Correctness.BalBSTFloorTest
import Specimen.Enum.Weighted

/-! Run `lake env lean Specimen/Correctness/AppliedSummaryDemo.lean`.
Both generators below use the same recursion and uniform pivot selection. The sole difference is
whether the discovered requirement filters the pivot candidates before sampling.
-/

namespace AppliedSummaryDemo
open Specimen Specimen.RequirementTheory BalBSTTest

attribute [local summary_rule] pivot_bounds

-- The source states what both children need; discovery computes the permitted pivot interval.
discover_summary permitted := fun (lo hi : Int) (left right : Nat) (pivot : Int) =>
  childCapacity lo hi pivot left right

instance (lo hi : Int) (left right : Nat) (pivot : Int) :
    Decidable (permitted lo hi left right pivot) := by
  unfold permitted
  infer_instance

def originalPivots (lo hi : Nat) : List Nat :=
  (List.range (hi - lo)).map (lo + ·)

def filteredPivots (lo hi left right : Nat) : List Nat :=
  (originalPivots lo hi).filter fun k => decide (permitted lo hi left right k)

-- Every retained pivot meets exactly the source child-capacity conditions.
theorem mem_filtered (lo hi left right k : Nat) :
    k ∈ filteredPivots lo hi left right ↔
      k ∈ originalPivots lo hi ∧ childCapacity lo hi k left right := by
  simp only [filteredPivots, List.mem_filter, decide_eq_true_eq]
  exact and_congr Iff.rfl (permitted.exact lo hi left right k).symm

def generate (useSummary : Bool) : Nat → Nat → Nat → WFinite Tree
  | 0, _, _ => pure .leaf
  | h + 1, lo, hi => do
    let childNeed := need 0 0 h
    let candidates := if useSummary then filteredPivots lo hi childNeed childNeed
      else originalPivots lo hi
    let k ← match candidates with
      | [] => Specimen.Fail.fail
      | k :: ks => elements (k :: ks) (by simp)
    let left ← generate useSummary h lo k
    let right ← generate useSummary h (k + 1) hi
    pure (.node left k right)

def success (g : WFinite Tree) : Rat :=
  match WFinite.entries? g with
  | none => 0
  | some es => es.foldl (fun p e => p + e.2) 0

-- Executable regressions: the improvement is in the generated distribution, not just a predicate.
#guard originalPivots 0 3 == [0, 1, 2]
#guard filteredPivots 0 3 1 1 == [1]
#guard success (generate false 2 0 3) == (1 / 3 : Rat)
#guard success (generate true 2 0 3) == 1
#guard success (generate false 3 0 7) == (1 / 63 : Rat)
#guard success (generate true 3 0 7) == 1
#guard success (generate true 3 0 6) == 0

def main : IO Unit := do
  IO.println "Perfect trees: same recursion, with and without the discovered pivot filter."
  IO.println "Success probabilities are exact fractions; there are no retries."
  for (h, width) in [(2, 3), (3, 7), (3, 6)] do
    let n := need 0 0 (h - 1)
    IO.println s!"\nRequested height {h}, keys [0,{width}), each child needs {n} keys:"
    IO.println s!"  Before: root candidates {originalPivots 0 width}"
    IO.println s!"          success probability {success (generate false h 0 width)}"
    IO.println s!"  After:  root candidates {filteredPivots 0 width n n}"
    IO.println s!"          success probability {success (generate true h 0 width)}"

#eval main

end AppliedSummaryDemo
