module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Tauto
public import Lean.Elab.Tactic.Omega

/-!
# Backward requirements, before generator integration

Requirements are predicates on arbitrary states. Implication orders their strength. Exact backward
transfer is preimage; conjunction combines premises and disjunction combines alternative rules.
Domain-specific theorems compress these predicates into intervals, finite sets, or resource bounds.
-/

@[expose] public section

namespace Specimen.RequirementTheory

universe u v w

abbrev Requirement (I : Type u) := I → Prop

/-- `p` is stronger than `q` when every state satisfying `p` satisfies `q`. -/
def Stronger (p q : Requirement I) : Prop := ∀ i, p i → q i

def pullback (f : I → J) (q : Requirement J) : Requirement I := fun i => q (f i)

theorem pullback_comp (f : I → J) (g : J → K) (q : Requirement K) :
    pullback f (pullback g q) = pullback (g ∘ f) q := rfl

theorem pullback_mono (f : I → J) (h : Stronger p q) :
    Stronger (pullback f p) (pullback f q) := fun i hi => h (f i) hi

/-- A proved necessary summary. Weak summaries may retain impossible states, but cannot prune a
    valid state. This is the safe interface for operations an analyzer cannot invert exactly. -/
structure Necessary (p : Requirement I) where
  pre : Requirement I
  sound : Stronger p pre

def Necessary.unknown (p : Requirement I) : Necessary p := ⟨fun _ => True, fun _ _ => trivial⟩

def Necessary.both (a : Necessary p) (b : Necessary q) :
    Necessary (fun i => p i ∧ q i) :=
  ⟨fun i => a.pre i ∧ b.pre i, fun i h => ⟨a.sound i h.1, b.sound i h.2⟩⟩

def Necessary.either (a : Necessary p) (b : Necessary q) :
    Necessary (fun i => p i ∨ q i) :=
  ⟨fun i => a.pre i ∨ b.pre i, fun i h => h.elim
    (fun hp => Or.inl (a.sound i hp)) (fun hq => Or.inr (b.sound i hq))⟩

def Necessary.back (f : I → J) (a : Necessary p) : Necessary (pullback f p) :=
  ⟨pullback f a.pre, pullback_mono f a.sound⟩

theorem Necessary.refute (a : Necessary p) (h : ¬ a.pre i) : ¬ p i :=
  fun hp => h (a.sound i hp)

/-- Backward propagation through a choice keeps the input-choice correlation. -/
def allowed (source : I → C → Prop) (next : I → C → J) (q : Requirement J) :
    I → C → Prop := fun i c => source i c ∧ q (next i c)

def enabled (p : I → C → Prop) : Requirement I := fun i => ∃ c, p i c

theorem valid_choice_preserved (source : I → C → Prop) (next : I → C → J)
    (q : Requirement J) (hs : source i c) (hq : q (next i c)) :
    allowed source next q i c := ⟨hs, hq⟩

/-- For finite candidates, filtering preserves exactly the choices satisfying the requirement. -/
theorem mem_filtered (xs : List C) (p : C → Prop) [DecidablePred p] :
    c ∈ xs.filter p ↔ c ∈ xs ∧ p c := by simp

/-- Abstract summaries are safe to use for pruning choices when their necessary direction is proved. -/
theorem necessary_choice_preserved (source : I → C → Prop) (next : I → C → J)
    (a : Necessary q) (h : allowed source next q i c) :
    allowed source next a.pre i c := ⟨h.1, a.sound _ h.2⟩

/-! An adjoint supplies an exact backward transfer for an ordered bound. Mere monotonicity does
not supply an inverse; operations without an adjoint can still provide a proved necessary summary. -/

theorem lower_preimage [Preorder α] [Preorder β] {f : α → β} {back : β → α}
    (h : GaloisConnection back f) (bound : β) (input : α) :
    bound ≤ f input ↔ back bound ≤ input := (h bound input).symm

theorem upper_preimage [Preorder α] [Preorder β] {f : α → β} {back : β → α}
    (h : GaloisConnection f back) (bound : β) (input : α) :
    f input ≤ bound ↔ input ≤ back bound := h input bound

/-! ## Ordered intervals over arbitrary key types -/

structure Interval (α : Type u) where
  lo : α
  hi : α

def Interval.contains [LE α] [LT α] (b : Interval α) : Requirement α :=
  fun x => b.lo ≤ x ∧ x < b.hi

def Interval.intersect [LinearOrder α] (a b : Interval α) : Interval α :=
  ⟨max a.lo b.lo, min a.hi b.hi⟩

theorem Interval.contains_intersect [LinearOrder α] (a b : Interval α) (x : α) :
    (a.intersect b).contains x ↔ a.contains x ∧ b.contains x := by
  simp only [contains, intersect, max_le_iff, lt_min_iff]
  tauto

theorem Interval.feasible [LinearOrder α] (b : Interval α) :
    (∃ x, b.contains x) ↔ b.lo < b.hi := by
  constructor
  · rintro ⟨x, hlo, hhi⟩; exact lt_of_le_of_lt hlo hhi
  · intro h; exact ⟨b.lo, le_rfl, h⟩

/-! ## Pulling child capacities back to a pivot

Integer endpoints avoid truncated subtraction. The key can be negative; capacities are nonnegative.
The exact equivalence preserves all valid pivots and proves infeasibility before sampling a pivot.
-/

def childCapacity (lo hi k : Int) (left right : Nat) : Prop :=
  lo ≤ k ∧ k < hi ∧ (left : Int) ≤ k - lo ∧ (right : Int) ≤ hi - (k + 1)

theorem pivot_bounds (lo hi k : Int) (left right : Nat) :
    childCapacity lo hi k left right ↔
      lo + (left : Int) ≤ k ∧ k < hi - (right : Int) := by
  unfold childCapacity
  omega

theorem pivot_exists (lo hi : Int) (left right : Nat) :
    (∃ k, childCapacity lo hi k left right) ↔
      (left : Int) + 1 + (right : Int) ≤ hi - lo := by
  constructor
  · rintro ⟨k, hk⟩; rw [pivot_bounds] at hk; omega
  · intro h; refine ⟨lo + left, ?_⟩; rw [pivot_bounds]; omega

-- Negative keys: the only viable pivot leaves two values on each side.
example : ∀ k, childCapacity (-3) 2 k 2 2 ↔ k = -1 := by
  intro k; rw [pivot_bounds]; omega

-- An AVL-style asymmetric branch: capacities 2 and 1 restrict the root to the third key.
example : ∀ k, childCapacity 0 4 k 2 1 ↔ k = 2 := by
  intro k; rw [pivot_bounds]; omega

example : ¬ ∃ k, childCapacity 0 4 k 2 2 := by rw [pivot_exists]; omega

/-! ## Contexts and capability sets: an ordered domain with incomparable requirements -/

def needs [DecidableEq α] (required : Finset α) : Requirement (Finset α) :=
  fun available => required ⊆ available

theorem needs_union [DecidableEq α] (a b ctx : Finset α) :
    needs (a ∪ b) ctx ↔ needs a ctx ∧ needs b ctx := Finset.union_subset_iff

/-- Pull a body requirement backward through extending the context with a binder. -/
theorem needs_insert [DecidableEq α] (required ctx : Finset α) (x : α) :
    needs required (insert x ctx) ↔ needs (required.erase x) ctx :=
  Finset.subset_insert_iff

/-- Stronger required sets induce stronger predicates on available contexts. -/
theorem needs_mono [DecidableEq α] {a b : Finset α} (h : a ⊆ b) :
    Stronger (needs b) (needs a) := fun _ hb => h.trans hb

/-- Compose two premise requirements with the backward transfer through a local binder. -/
theorem pair_under_binder [DecidableEq α] (a b ctx : Finset α) (x : α) :
    needs (a ∪ b) (insert x ctx) ↔ needs (a.erase x ∪ b.erase x) ctx := by
  rw [needs_union, needs_insert, needs_insert, needs_union]

-- A bound variable is discharged locally; the remaining free variable must be available.
example (ctx : Finset String) :
    needs {"bound", "free"} (insert "bound" ctx) ↔ "free" ∈ ctx := by
  rw [needs_insert]
  simp [needs]

-- Alternative rules retain disjunction. Union would incorrectly require both capabilities.
example : (needs {"read"} ({"read"} : Finset String) ∨
    needs {"write"} {"read"}) ∧ ¬ needs {"read", "write"} {"read"} := by
  unfold needs
  decide

/-! ## Size and depth are different transfers for the same pair of child requirements -/

theorem size_children (l r budget : Nat) :
    (∃ a b, l ≤ a ∧ r ≤ b ∧ 1 + a + b ≤ budget) ↔ 1 + l + r ≤ budget := by
  constructor
  · rintro ⟨a, b, hl, hr, hb⟩; omega
  · intro h; exact ⟨l, r, le_rfl, le_rfl, h⟩

theorem depth_children (l r budget : Nat) :
    (l + 1 ≤ budget ∧ r + 1 ≤ budget) ↔ 1 + max l r ≤ budget := by omega

/-- A joint rule combines interval capacity, arbitrary capabilities, and an additive budget.
    Eliminating the pivot and split choices preserves exactly the feasible parent states. -/
theorem joint_requirements [DecidableEq α] (lo hi : Int) (left right : Nat)
    (a b ctx : Finset α) (binder : α) (budget : Nat) :
    (∃ k l r, childCapacity lo hi k left right ∧ needs (a ∪ b) (insert binder ctx) ∧
      left ≤ l ∧ right ≤ r ∧ 1 + l + r ≤ budget) ↔
    (left : Int) + 1 + (right : Int) ≤ hi - lo ∧
      needs (a.erase binder ∪ b.erase binder) ctx ∧ 1 + left + right ≤ budget := by
  constructor
  · rintro ⟨k, l, r, hk, hc, hl, hr, hb⟩
    exact ⟨(pivot_exists lo hi left right).mp ⟨k, hk⟩,
      (pair_under_binder a b ctx binder).mp hc,
      (size_children left right budget).mp ⟨l, r, hl, hr, hb⟩⟩
  · rintro ⟨hw, hc, hb⟩
    obtain ⟨k, hk⟩ := (pivot_exists lo hi left right).mpr hw
    exact ⟨k, left, right, hk, (pair_under_binder a b ctx binder).mpr hc,
      le_rfl, le_rfl, hb⟩

end Specimen.RequirementTheory
