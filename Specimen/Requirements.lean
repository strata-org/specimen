import Specimen.BasaltClasses

/-!
# Requirements on arbitrary recursive input states

A finite rule expansion exposes the choices made before recursive calls, including generated
arguments. Analysis retains the choices whose child states are feasible and computes their additive
budget requirements. The state and choice types are arbitrary; only the resource budget is a Nat.

The rank certifies termination of this analysis, independently of the generator's size budget.
Expansions must enumerate every alternative for completeness. This module does not extract such
expansions from Lean inductives or schedules yet.
-/

namespace Specimen.Requirements

/-- One instantiated rule, retaining the constructor and generated arguments in `choice`. -/
structure Rule (I C : Type) where
  choice : C
  cost : Nat
  children : List I
  deriving Repr

/-- A finite, well founded expansion of a relation at its actual input states. -/
structure System (I C : Type) where
  rules : I → List (Rule I C)
  rank : I → Nat
  decreases : ∀ i r, r ∈ rules i → ∀ j ∈ r.children, rank j < rank i

/-- Add independent child requirements. An impossible child makes the rule impossible. -/
def sum : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: ns => (n + ·) <$> sum ns

/-- Choose the cheapest feasible alternative, preserving impossibility when none applies. -/
def minimum : List (Option Nat) → Option Nat
  | [] => none
  | none :: ns => minimum ns
  | some n :: ns => some (match minimum ns with | none => n | some m => min n m)

/-- Every feasible alternative bounds the selected minimum from above. -/
theorem minimum_le (xs : List (Option Nat)) (n : Nat) (h : some n ∈ xs) :
    ∃ m, minimum xs = some m ∧ m ≤ n := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | none => exact ih (by simpa using h)
    | some k =>
      simp only [List.mem_cons, Option.some.injEq] at h
      cases he : minimum xs with
      | none =>
        rcases h with h | h
        · subst k; exact ⟨n, by simp [minimum, he], Nat.le_refl _⟩
        · obtain ⟨m, hm, _⟩ := ih h; rw [he] at hm; contradiction
      | some m =>
        refine ⟨min k m, by simp [minimum, he], ?_⟩
        rcases h with h | h
        · subst k; exact Nat.min_le_left _ _
        · obtain ⟨v, hv, hn⟩ := ih h
          rw [he] at hv
          cases hv
          exact Nat.le_trans (Nat.min_le_right _ _) hn

private def atDepth (s : System I C) : Nat → I → Option Nat
  | 0, _ => none
  | d + 1, i => minimum ((s.rules i).map fun r =>
      (r.cost + ·) <$> sum (r.children.map (atDepth s d)))

/-- Exact minimum budget in the finite expansion; `none` means no feasible derivation.
    Rank bounds the recursion depth, so exhausting the internal depth cannot discard a derivation. -/
def System.requirement (s : System I C) (i : I) : Option Nat :=
  atDepth s (s.rank i + 1) i

private theorem atDepth_stable (s : System I C) (d : Nat) :
    ∀ i d', s.rank i < d → s.rank i < d' → atDepth s d i = atDepth s d' i := by
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro i d' hd hd'
    cases d' with
    | zero => omega
    | succ d' =>
      simp only [atDepth]
      congr 1
      apply List.map_congr_left
      intro r hr
      have he : r.children.map (atDepth s d) = r.children.map (atDepth s d') := by
        apply List.map_congr_left
        intro j hj
        have h := s.decreases i r hr j hj
        exact ih j d' (by omega) (by omega)
      rw [he]

/-- The public analysis obeys the rule equations at every child input, independent of rank padding. -/
theorem System.requirement_eq (s : System I C) (i : I) :
    s.requirement i = minimum ((s.rules i).map fun r =>
      (r.cost + ·) <$> sum (r.children.map s.requirement)) := by
  unfold System.requirement
  change minimum ((s.rules i).map fun r =>
    (r.cost + ·) <$> sum (r.children.map (atDepth s (s.rank i)))) = _
  congr 1
  apply List.map_congr_left
  intro r hr
  have he : r.children.map (atDepth s (s.rank i)) =
      r.children.map (fun j => atDepth s (s.rank j + 1) j) := by
    apply List.map_congr_left
    intro j hj
    exact atDepth_stable s _ j _ (s.decreases i r hr j hj) (by omega)
  rw [he]

/-- One feasible alternative and the budgets its children need. -/
structure Alternative (I C : Type) where
  rule : Rule I C
  childFloors : List Nat
  deriving Repr

/-- Inspect each child at its actual arguments and retain only jointly feasible alternatives. -/
def System.alternatives (s : System I C) (i : I) : List (Alternative I C) :=
  (s.rules i).filterMap fun r => do
    let floors ← r.children.mapM s.requirement
    pure ⟨r, floors⟩

/-- Prune alternatives that cannot fit the available resource budget. -/
def System.within (s : System I C) (i : I) (budget : Nat) : List (Alternative I C) :=
  (s.alternatives i).filter fun a => a.rule.cost + a.childFloors.sum ≤ budget

/-- Sample uniformly from feasible instantiated rules, including their generated argument choices.
    The caller executes the selected rule, sharing the remaining budget using `childFloors`. -/
def System.choose {G : Type → Type} [Gen G] [Specimen.Fail G]
    (s : System I C) (i : I) (budget : Nat) : G (Alternative I C) :=
  match s.within i budget with
  | [] => Specimen.Fail.fail
  | a :: as => elements (a :: as) (by simp)

end Specimen.Requirements
