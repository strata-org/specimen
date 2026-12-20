import Specimen.Correctness.BalBSTFloorTest
import Specimen.Enum.WeightedBacktrackWith

/-!
Run `lake env lean Specimen/Correctness/BalBSTFloorDemo.lean`.
Exact probabilities, including retries, at `ExceptT Exhaustion WFinite`.
Probabilities are computed exactly and displayed as percentages to one decimal place.
Node distributions are conditional on success.
The baselines use the same random budget splitter as the derived policy: zero floors, or a fixed
reserve of half the equal share. All policies use the same pivot generator and constructor weights.
The hand-written floor is a reference. Budgets are swept from the minimum upward, including cases
where fixed reserves round down to zero, so floor effects are not inferred from one budget alone.
The depth baseline gives every child the full remaining depth, initialized to the requested height.
It may produce more nodes than the other rows' node budget. Its leaf-size input stays the same as
the other policies, and all policies use enough fuel for their own structural budget.
-/

namespace BalBSTTest.Demo
open Specimen

abbrev Exact := ExceptT Exhaustion WFinite
abbrev Worker := Nat → Nat → Nat → Nat → Nat → Nat → Exact Tree

def perfectPolicies : List (String × Worker) := [
  ("zero-floor", Uniform.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Uniform),
  ("half-share", HalfFloor.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_HalfFloor),
  ("derived", Derived.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived),
  ("hand", Hand.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Hand)]

def avlPolicies : List (String × Worker) := [
  ("zero-floor", Uniform.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Uniform),
  ("half-share", HalfFloor.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_HalfFloor),
  ("derived", Derived.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived),
  ("hand", Hand.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Hand)]

def nodes : Tree → Nat
  | .leaf => 0
  | .node l _ r => 1 + nodes l + nodes r

def percent (p : Rat) : String :=
  let n := (1000 * p.num / (p.den : Int)).toNat
  s!"{n / 10}.{n % 10}%"

def pad (s : String) (width : Nat) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

def showCase (kind : String) (policies : List (String × Worker))
    (depthWorker : Worker) (height width size : Nat) : IO Unit := do
  IO.println s!"\n{kind} h={height} keys=[0,{width}) size={size}"
  IO.println "  policy      budget    success  refute   exhaust  nodes | success"
  for (name, worker) in (policies ++ [("depth", depthWorker)]) do
    let budget := if name == "depth" then height else size
    let unit := if name == "depth" then "depth" else "nodes"
    match WFinite.entries? (worker (budget + 1) size budget 0 width height).run with
    | none => throw (IO.userError s!"{name}: undefined finite interpretation")
    | some es =>
      let successes := es.filterMap fun (o, p) => match o with
        | .ok t => some (t, p)
        | .error _ => none
      let success := successes.foldl (fun s e => s + e.2) (0 : Rat)
      let labelled := es.foldl (fun s (o, p) => match o with
        | .error _ => s + p
        | .ok _ => s) (0 : Rat)
      let refuted := 1 - es.foldl (fun s e => s + e.2) (0 : Rat)
      let histogram := if success == 0 then "—" else
        String.intercalate ", " ((WFinite.pushforward nodes successes).map fun (n, p) =>
          s!"{n}:{percent (p / success)}")
      IO.println s!"  {pad name 12}{pad s!"{unit}={budget}" 10}{pad (percent success) 9}{pad (percent refuted) 9}{pad (percent labelled) 9}{histogram}"

def main : IO Unit := do
  IO.println "Random budget splits: zero-floor vs fixed half-share reserve vs input-dependent floors."
  IO.println "Hand is the reference floor; all results include constructor retries."
  IO.println "Depth gives each child the entire remaining depth; it can exceed the node budget."
  for size in [3, 4, 5] do
    showCase "Perfect" perfectPolicies Depth.specimen_gen_BalBSTTest_BalBST_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Depth 2 4 size
  for size in [2, 3, 4, 5] do
    showCase "AVL" avlPolicies Depth.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Depth 2 4 size
  for size in [4, 5] do
    showCase "AVL" avlPolicies Depth.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Depth 3 5 size

#eval main

end BalBSTTest.Demo
