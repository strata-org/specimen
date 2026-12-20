import Basalt.Combinators

namespace Specimen.SymbolicBounds

/-- What both children require of the pivot. -/
def Fits (lo hi left right key : Nat) : Prop :=
  lo ≤ key ∧ key < hi ∧ left ≤ key - lo ∧ right ≤ hi - (key + 1)

/-- Solve the child requirements symbolically, preserving exactly the permitted keys. -/
theorem fits_iff (lo hi left right key : Nat) :
    Fits lo hi left right key ↔ lo + left ≤ key ∧ key < hi - right := by
  unfold Fits
  omega

/-- Draw directly in the derived interval. There is no rejection step. -/
def pivot {G : Type → Type} [Gen G] (lo hi left right : Nat)
    (fits : 1 + left + right ≤ hi - lo) : G {key // Fits lo hi left right key} := do
  have nonempty : lo + left ≤ hi - right - 1 := by omega
  let key ← RandomChoice.choose (lo + left) (hi - right - 1) nonempty
  pure ⟨key.down.val, by
    have h := key.down.property
    rw [fits_iff]
    omega⟩

inductive Branch where
  | even | left | right
  deriving DecidableEq, Repr

/-- Select among at most three viable constructor shapes. This is a fixed-size branch decision,
    not a scan of the key domain. The selected shape carries its viability proof. -/
def branch {G : Type → Type} [Gen G] (P : Branch → Prop) [DecidablePred P]
    (existsBranch : ∃ b, P b) : G {b // P b} := do
  let candidates := ([Branch.even, .left, .right]).filter (fun b => decide (P b))
  have hn : candidates ≠ [] := by
    intro he
    obtain ⟨b, hb⟩ := existsBranch
    have hm : b ∈ candidates := by cases b <;> simp_all [candidates]
    simp [he] at hm
  let chosen ← elements candidates.attach (by simpa using hn)
  have hp : P chosen.val := by
    have hm := chosen.property
    simp only [candidates, List.mem_filter, decide_eq_true_eq] at hm
    exact hm.2
  pure ⟨chosen.val, hp⟩

end Specimen.SymbolicBounds
