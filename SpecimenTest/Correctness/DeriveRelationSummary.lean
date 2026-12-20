import Specimen.DeriveRelationSummary

namespace RelationSummaryTest
universe u
open Specimen.RequirementTheory

-- This is the entire input to the tool: the relation definition.
-- Each constructor describes one recipe and the ingredients it needs.
inductive Lunch (pantry : Finset String) : String → Prop where
  | cheese : "cheese" ∈ pantry → Lunch pantry "cheese sandwich"
  | tuna : "tuna" ∈ pantry → Lunch pantry "tuna sandwich"
  | hummus : "hummus" ∈ pantry → Lunch pantry "hummus sandwich"

-- Position 1 is the sandwich name. Hide it to ask whether ANY lunch can be made.
derive_relation_summary hasLunch from Lunch outputs [1]
#print hasLunch
#check hasLunch.relation_iff

example (pantry : Finset String) :
    (∃ dish, Lunch pantry dish) ↔ hasLunch pantry := hasLunch.relation_iff pantry

example (pantry : Finset String) :
    hasLunch pantry ↔ "cheese" ∈ pantry ∨ "tuna" ∈ pantry ∨ "hummus" ∈ pantry := by rfl

-- Hide nothing: discover the condition for a SPECIFIC sandwich instead.
derive_relation_summary canMake from Lunch outputs []
example : canMake {"cheese", "hummus"} "cheese sandwich" := by simp [canMake]
example : ¬ canMake {"cheese", "hummus"} "tuna sandwich" := by simp [canMake]

-- A second inductive calls Lunch. Its summary reuses the first discovered summaries automatically.
inductive Order (pantry : Finset String) : Nat → Prop where
  | pack (dish : String) : Lunch pantry dish → Order pantry 1
derive_relation_summary canOrder from Order outputs [1]
example (pantry : Finset String) :
    canOrder pantry ↔ "cheese" ∈ pantry ∨ "tuna" ∈ pantry ∨ "hummus" ∈ pantry := by rfl

-- Another relation: read its constructor and eliminate its generated pivot automatically.
inductive Room (lo hi : Int) (left right : Nat) : Int → Prop where
  | place (pivot : Int) : childCapacity lo hi pivot left right → Room lo hi left right pivot

derive_relation_summary roomExists from Room outputs [4]
example (lo hi : Int) (left right : Nat) :
    roomExists lo hi left right ↔ (left : Int) + 1 + (right : Int) ≤ hi - lo := by rfl

-- Recursive relations can at least expose their exact one-step conditions. We do NOT assert
-- that recursion has disappeared from this summary.
inductive Path : Nat → Prop where
  | zero : Path 0
  | next (n : Nat) : Path n → Path (n + 1)

derive_relation_summary pathStep from Path outputs []
#check pathStep.relation_iff

-- An empty relation has no viable constructor.
inductive Impossible : Nat → Prop
derive_relation_summary impossible from Impossible outputs []
example (n : Nat) : ¬ impossible n := by simp [impossible]

-- Element types are arbitrary, and the element to generate is a uniform constructor parameter.
inductive Pick (α : Type u) (available : Finset α) : α → Prop where
  | choose (x : α) : x ∈ available → Pick α available x

derive_relation_summary canPick from Pick outputs [2]
example (α : Type u) (available : Finset α) :
    (∃ x, Pick α available x) ↔ canPick α available := canPick.relation_iff α available

-- Multiple generated values, with their correlation preserved.
inductive PairSum (n : Int) : Int → Int → Prop where
  | make (a b : Int) : a + b = n → PairSum n a b
derive_relation_summary pairExists from PairSum outputs [1, 2]
example (n : Int) : (∃ a b, PairSum n a b) ↔ pairExists n := pairExists.relation_iff n

#print axioms hasLunch.relation_iff
#print axioms roomExists.relation_iff

end RelationSummaryTest
