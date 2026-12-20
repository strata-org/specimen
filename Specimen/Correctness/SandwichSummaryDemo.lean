import Specimen.DeriveRelationSummary
import Specimen.Enum.Weighted
import Basalt.Combinators

/-!
# A sandwich example: avoid choosing a recipe we cannot finish

Run:
  lake env lean Specimen/Correctness/SandwichSummaryDemo.lean

The menu offers cheese, tuna, or hummus sandwiches. A sandwich needs bread and its filling.
The kitchen supplies bread. The pantry contains cheese and hummus, but no tuna.

BEFORE: choose from the whole menu, then discover whether we have the ingredients.
AFTER: work backward from the recipe, discover what the pantry must provide, and use that
condition to remove impossible menu choices BEFORE choosing.

There are no trees, heights, key intervals, or numeric budgets in this example.
-/

namespace SandwichSummaryDemo
open Specimen Specimen.RequirementTheory

inductive Filling where
  | cheese | tuna | hummus
  deriving DecidableEq, BEq, Repr

inductive Ingredient where
  | bread
  | filling (f : Filling)
  deriving DecidableEq, Repr

def Filling.name : Filling → String
  | .cheese => "cheese"
  | .tuna => "tuna"
  | .hummus => "hummus"

-- This is the recipe, BEFORE any analysis:
--   required ingredients = {bread, chosen filling}
--   available ingredients = pantry, plus the bread supplied by the kitchen.
-- The tool reads this inductive definition directly. There is no separate formula supplied to it.
inductive Recipe (pantry : Finset Ingredient) (chosen : Filling) : Prop where
  | make : ({Ingredient.bread} ∪ {Ingredient.filling chosen} : Finset Ingredient) ⊆
      insert Ingredient.bread pantry → Recipe pantry chosen

derive_relation_summary canMake from Recipe outputs []

-- Discovery emits:
--   canMake pantry chosen = (Ingredient.filling chosen ∈ pantry)
-- Bread disappeared from the pantry requirement because the kitchen supplies it.
-- This assertion checks the generated answer; it is not an input to discovery.
example (pantry : Finset Ingredient) (chosen : Filling) :
    canMake pantry chosen ↔ Ingredient.filling chosen ∈ pantry := by rfl

-- The generator needs executable yes/no checks for the recipe and discovered condition.
-- These instances ask Lean to use the finite-set membership decision procedures.
instance (pantry : Finset Ingredient) (chosen : Filling) :
    Decidable (canMake pantry chosen) := by unfold canMake; infer_instance

def menu : List Filling := [.cheese, .tuna, .hummus]
def pantry : Finset Ingredient := [.filling .cheese, .filling .hummus].toFinset

-- Actually attempt the recipe. A failed attempt returns none, rather than a sandwich.
-- Both generators below use this SAME check against the ORIGINAL recipe.
def tryMake (available : Finset Ingredient) (chosen : Filling) : Option String :=
  if ({Ingredient.bread} ∪ {Ingredient.filling chosen} : Finset Ingredient) ⊆
      insert Ingredient.bread available then some s!"{chosen.name} sandwich" else none

-- Use the discovered condition to answer: "which menu choices can this pantry support?"
def possibleMenu (available : Finset Ingredient) : List Filling :=
  menu.filter fun chosen => decide (canMake available chosen)

-- Before: uniform choice among all three fillings. Tuna is chosen one third of the time;
-- tryMake then fails because it cannot find tuna in the pantry.
def before (available : Finset Ingredient) : WFinite (Option String) := do
  let chosen ← elements menu (by simp [menu])
  pure (tryMake available chosen)

-- After: the discovered condition removes tuna before the random choice.
-- We still run the original recipe check, so this cannot hide an invalid sandwich.
def after (available : Finset Ingredient) : WFinite (Option String) := do
  match possibleMenu available with
  | [] => pure none
  | chosen :: rest =>
    let chosen ← elements (chosen :: rest) (by simp)
    pure (tryMake available chosen)

-- The generated equivalence theorem guarantees we removed exactly the impossible choices.
theorem menu_preserves_recipes (available : Finset Ingredient) (chosen : Filling) :
    chosen ∈ possibleMenu available ↔ chosen ∈ menu ∧ Recipe available chosen := by
  simp only [possibleMenu, List.mem_filter, decide_eq_true_eq]
  exact and_congr Iff.rfl (canMake.relation_iff available chosen).symm

-- These are exact probabilities, not a sampling estimate.
def successProbability (g : WFinite (Option String)) : Rat :=
  match WFinite.entries? g with
  | none => 0
  | some es => es.foldl (fun total (result, probability) =>
      if result.isSome then total + probability else total) 0

#guard possibleMenu pantry == [.cheese, .hummus]
#guard successProbability (before pantry) == (2 / 3 : Rat)
#guard successProbability (after pantry) == 1
-- If the pantry is empty, neither generator can make a sandwich: discovery does not invent food.
#guard successProbability (after ∅) == 0

def main : IO Unit := do
  IO.println "The kitchen supplies bread. The pantry has cheese and hummus, but no tuna."
  IO.println "Discovery works backward from: 'the sandwich needs bread and its chosen filling'."
  IO.println "It finds: 'the pantry must contain the chosen filling'."
  IO.println "\nBEFORE: choose a recipe, then try to make it:"
  for chosen in menu do
    IO.println s!"  Choose {chosen.name}: {match tryMake pantry chosen with | some s => s | none => "FAIL: tuna is missing"}"
  IO.println s!"  Success probability: {successProbability (before pantry)}"
  IO.println "\nAFTER: apply the discovered condition before choosing:"
  IO.println s!"  Available choices: {(possibleMenu pantry).map Filling.name}"
  IO.println s!"  Success probability: {successProbability (after pantry)}"
  IO.println "  Cheese and hummus sandwiches are both still possible."

#eval main

end SandwichSummaryDemo
