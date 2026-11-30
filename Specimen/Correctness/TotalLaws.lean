import Specimen.Correctness.SuccObs
import Specimen.Correctness.ReachObs
import Specimen.TotalFor

/-!
# Total producers at the distribution's support

`LawfulHolds SGen`, so that a total producer's `run_holds` applies at `SGen`, and the walk rules for
`TotalFor.run`: it produces exactly the values satisfying the predicate.
-/

namespace Specimen.Correctness

open Specimen

instance : LawfulHolds SGen where
  Holds m Q := ∃ x, Produces m x ∧ Q x
  holds_pure := by simp
  holds_bind := by
    simp only [produces_bind_iff]
    exact ⟨fun ⟨b, ⟨a, ha, hb⟩, q⟩ => ⟨a, ha, b, hb, q⟩, fun ⟨a, ha, b, hb, q⟩ => ⟨b, ⟨a, ha, hb⟩, q⟩⟩
  holds_fail := by
    simp only [not_exists, not_and]; intro _ _ x h; exact absurd h (not_produces_refute _)
  holds_backtrack := by
    simp only [produces_backtrack_iff]
    exact ⟨fun ⟨x, ⟨b, hb, hw, hx⟩, q⟩ => ⟨b, hb, hw, x, hx, q⟩,
      fun ⟨b, hb, hw, x, hx, q⟩ => ⟨x, ⟨b, hb, hw, hx⟩, q⟩⟩

variable {α : Type} {P : α → Prop} [TotalFor α P]

/-- The total program at `SGen`, through the generator monad's instances, produces exactly the values
    satisfying `P`. -/
theorem produces_run_iff {x : α} :
    Produces (@TotalFor.run α P _ SGen (@instMonadOfGen SGen _) _ _ : SGen α) x ↔ P x := by
  have := TotalFor.run_holds (P := P) (G := SGen) (· = x)
  simp only [LawfulHolds.Holds, exists_eq_right] at this
  exact this

@[gen_rule]
theorem le_succ_run {post : α → Prop} :
    (∀ x, P x → post x) ≤ succObs.spec (@TotalFor.run α P _ SGen (@instMonadOfGen SGen _) _ _) post :=
  fun h x hx => h x (produces_run_iff.mp hx)

@[gen_rule]
theorem le_reach_run {post : α → Prop} :
    (∃ x, P x ∧ post x) ≤ reachObs.spec (@TotalFor.run α P _ SGen (@instMonadOfGen SGen _) _ _) post :=
  fun ⟨x, hx, hp⟩ => ⟨x, produces_run_iff.mpr hx, hp⟩

end Specimen.Correctness
