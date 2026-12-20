import Specimen.Correctness.RequirementTheory

/-!
An exact recursive input check. The step may inspect only smaller states through its callback.
The caller must prove that its step describes the original relation, including all search bounds.
There is no fuel cutoff and no assumption that failure to find a witness means impossibility.
-/

namespace Specimen.RecursiveSummary

/-- `step` describes one constructor layer. It must be decidable when recursive answers are. -/
structure Problem (I : Type) where
  rank : I → Nat
  step : I → (I → Prop) → Prop
  dec : ∀ i prev, DecidablePred prev → Decidable (step i prev)

private structure Answer where
  proposition : Prop
  decision : Decidable proposition

def Problem.check (p : Problem I) (i : I) : Bool :=
  let answer := fun j => if _h : p.rank j < p.rank i then
    (⟨p.check j = true, inferInstance⟩ : Answer) else ⟨False, isFalse id⟩
  @decide (p.step i (fun j => (answer j).proposition))
    (p.dec i (fun j => (answer j).proposition) (fun j => (answer j).decision))
termination_by p.rank i
decreasing_by all_goals assumption

/-- A proved constructor equation makes the computed check exact, in both directions. -/
theorem Problem.correct (p : Problem I) (P : I → Prop)
    (equation : ∀ i, P i ↔ p.step i (fun j => p.rank j < p.rank i ∧ P j)) :
    ∀ i, P i ↔ p.check i = true := by
  intro i
  induction i using (measure p.rank).wf.induction with
  | h i ih =>
    rw [equation]
    simp only [Problem.check, decide_eq_true_eq]
    have he : (fun j => p.rank j < p.rank i ∧ P j) =
        (fun j => (if h : p.rank j < p.rank i then
          (⟨p.check j = true, inferInstance⟩ : Answer) else ⟨False, isFalse id⟩).proposition) := by
      funext j
      apply propext
      by_cases hj : p.rank j < p.rank i
      · simp only [hj, true_and, dite_true]
        exact ih j hj
      · simp [hj]
    rw [he]

end Specimen.RecursiveSummary
