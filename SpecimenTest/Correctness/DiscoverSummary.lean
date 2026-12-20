import Specimen.SummaryTransfers

open Specimen.RequirementTheory

namespace SummaryDiscoveryTest

universe u

-- Only the source constraints are provided. No target summary or witness is supplied.
discover_summary node := fun (lo hi : Int) (left right budget : Nat)
    (a b ctx : Finset String) (binder : String) =>
  ∃ k, childCapacity lo hi k left right ∧
    needs (a ∪ b) (insert binder ctx) ∧
    ∃ l r, left ≤ l ∧ right ≤ r ∧ 1 + l + r ≤ budget

#print node
#check node.exact

-- This asserts the discovered shape, including elimination of every generated argument.
-- It is a regression check after discovery, not an input to the discovery command.
example (lo hi : Int) (left right budget : Nat) (a b ctx : Finset String) (x : String) :
    node lo hi left right budget a b ctx x ↔
      (left : Int) + 1 + (right : Int) ≤ hi - lo ∧
      (needs (a.erase x) ctx ∧ needs (b.erase x) ctx) ∧ 1 + left + right ≤ budget := by
  rfl

-- A different domain and a different rule shape: alternatives and nested binders.
discover_summary contextRule := fun (a b c ctx : Finset String) (x y : String) =>
  (needs a (insert x (insert y ctx)) ∧ needs b (insert y ctx)) ∨ needs c ctx

#print contextRule

-- The generated result can refute an impossible rule, without searching over any pivots.
example : ¬ node 0 4 2 2 100 {"read"} {"write"} {"read", "write"} "local" := by
  simp [node]

example : node (-3) 2 2 2 5 {"local"} {"read"} {"read"} "local" := by
  simp [node, needs]

-- The generated theorem certifies equivalence with the original existential constraints.
example (lo hi : Int) (l r budget : Nat) (a b ctx : Finset String) (x : String) :
    node.source lo hi l r budget a b ctx x ↔ node lo hi l r budget a b ctx x :=
  node.exact lo hi l r budget a b ctx x

-- Context discovery stays polymorphic, with no numeric argument types.
discover_summary polyContext := fun (α : Type) [DecidableEq α]
    (a b ctx : Finset α) (x : α) => needs (a ∪ b) (insert x ctx)

example (α : Type) [DecidableEq α] (a b ctx : Finset α) (x : α) :
    polyContext α a b ctx x ↔ needs (a.erase x) ctx ∧ needs (b.erase x) ctx := by
  rfl

-- Discovery retains constraints for which no transfer law is registered.
discover_summary opaqueRule := fun (α : Type) (p : α → Prop) (i : α)
    (a b ctx : Finset String) (x : String) => needs (a ∪ b) (insert x ctx) ∧ p i

example (α : Type) (p : α → Prop) (i : α) (a b ctx : Finset String) (x : String) :
    opaqueRule α p i a b ctx x ↔
      (needs (a.erase x) ctx ∧ needs (b.erase x) ctx) ∧ p i := by rfl

-- Universes are preserved for arbitrary input types, including types above Type 0.
discover_summary opaqueUniverse := fun (α : Type u) (p : α → Prop) (i : α) => p i

example (α : Type u) (p : α → Prop) (i : α) : opaqueUniverse α p i ↔ p i := by rfl

#print axioms node.exact
#print axioms polyContext.exact

end SummaryDiscoveryTest
