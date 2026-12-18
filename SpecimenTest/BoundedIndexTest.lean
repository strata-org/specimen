import Specimen
import Specimen.Basalt

/-! A fresh index bounded by a premise that is not an inductive (`i < n`) and used again later:
the derived generator draws it from the premise's total producer, so the rule is total. Before,
the search rejected producing it from `<` (it has no mode to derive) and guessed it instead. -/

namespace BoundedIndexTest

instance (n : Nat) : Specimen.TotalFor Nat (fun k => k < n) :=
  Specimen.TotalFor.ofCandidates (List.range n) fun _ h => List.mem_range.mpr h

inductive PickAt : List Nat → Nat → List Nat → Prop where
  | none : ∀ xs, PickAt xs 0 []
  | head : ∀ x xs, PickAt (x :: xs) 1 [x]
  | tail : ∀ x xs i ps, PickAt xs (i + 1) ps → PickAt (x :: xs) (i + 2) ps

inductive Pick : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → Pick xs ps

-- Against Basalt the generator draws the index from the total producer: the rule is a total
-- program (a `TotalFor` instance is derived).
set_option specimen.emitBasalt true in
set_option specimen.scoreType "Scoring.BudgetAwareScore" in
#guard_msgs (drop info) in
derive_mutual generator (fun xs => ∃ ps, Pick xs ps)

example (xs : List Nat) : Specimen.TotalFor (List Nat) (fun ps => Pick xs ps) := inferInstance

/-- The same rule against Plausible, which has no total draw: the index is still guessed, and the
    derivation succeeds as before. -/
inductive Pick' : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → Pick' xs ps

set_option specimen.scoreType "Scoring.BudgetAwareScore" in
#guard_msgs (drop info) in
derive_mutual generator (fun xs => ∃ ps, Pick' xs ps)

-- the generator exists, not only no error
example : ArbitrarySizedSuchThat (List Nat) (fun ps => Pick' [1, 2] ps) := inferInstance

end BoundedIndexTest
