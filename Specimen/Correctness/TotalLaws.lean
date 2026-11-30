import Specimen.Correctness.SuccObs
import Specimen.Correctness.ReachObs
import Specimen.TotalFor

/-!
# Total producers at the distribution's support

`LawfulHolds SGen`, so that a total producer's `run_holds` applies at `SGen`, and the walk rules for
`TotalFor.run` and `TotalFor.uniform`: both produce exactly the values satisfying the predicate.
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

/-- A total producer's draw produces exactly the values satisfying its predicate. -/
@[simp] theorem produces_uniform_iff {x : α} :
    Produces (TotalFor.uniform (P := P) : SGen α) x ↔ P x := by
  unfold TotalFor.uniform
  rw [produces_backtrack_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, h⟩
    rw [produces_pure_iff.mp h]
    exact (TotalFor.mem_all _).1 hy
  · intro h
    exact ⟨_, ⟨x, (TotalFor.mem_all x).2 h, rfl⟩, Nat.one_pos, produces_pure_iff.mpr rfl⟩

/-- The draw at `SGen` through the generator monad's instances, as a derived worker states it. -/
theorem uniformGen_eq :
    (@TotalFor.uniform α P _ SGen (@instMonadOfGen SGen _) _) = TotalFor.uniform (P := P) := rfl

@[gen_rule]
theorem le_succ_uniform {post : α → Prop} :
    (∀ x, P x → post x) ≤ succObs.spec (@TotalFor.uniform α P _ SGen (@instMonadOfGen SGen _) _) post :=
  fun h x hx => h x (produces_uniform_iff.mp (uniformGen_eq (P := P) ▸ hx))

@[gen_rule]
theorem le_reach_uniform {post : α → Prop} :
    (∃ x, P x ∧ post x) ≤ reachObs.spec (@TotalFor.uniform α P _ SGen (@instMonadOfGen SGen _) _) post :=
  fun ⟨x, hx, hp⟩ => ⟨x, uniformGen_eq (P := P) ▸ produces_uniform_iff.mpr hx, hp⟩

/-- The total program at `SGen`, through the generator monad's instances as a derived generator draws
    from it, produces exactly the values satisfying `P`. -/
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
