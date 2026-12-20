import Specimen.DiscoverSummary

namespace Specimen.RequirementTheory

-- Normalize independent existentials first; these forms are what the simplifier exposes under
-- conjunctions. The transfer library is independent of the example's complete rule.
@[summary_rule] theorem split_eliminate (left right budget : Nat) :
    (∃ l, left ≤ l ∧ ∃ r, right ≤ r ∧ 1 + l + r ≤ budget) ↔
      1 + left + right ≤ budget := by
  constructor
  · rintro ⟨l, hl, r, hr, hb⟩; omega
  · intro h; exact ⟨left, le_rfl, right, le_rfl, h⟩

attribute [summary_rule] pivot_exists size_children needs_insert needs_union Finset.erase_union_distrib
attribute [summary_rule] exists_and_left exists_and_right exists_or
attribute [summary_rule] Finset.union_subset_iff Finset.singleton_subset_iff Finset.mem_insert

end Specimen.RequirementTheory
