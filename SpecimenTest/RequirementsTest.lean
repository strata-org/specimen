import Specimen.Requirements

open Specimen.Requirements

namespace RequirementsTest

/-- Keys are arbitrary values, ordered by their position in the supplied list. -/
structure Pivot (α : Type) where
  key : α
  leftHeight : Nat
  rightHeight : Nat
  deriving Repr

def pivots (keys : List α) (l r : Nat) : List (Rule (List α × Nat) (Option (Pivot α))) :=
  keys.zipIdx.map fun (key, k) =>
    ⟨some ⟨key, l, r⟩, 1, [(keys.take k, l), (keys.drop (k + 1), r)]⟩

theorem pivots_decrease (keys : List α) (l r h : Nat) (hl : l < h) (hr : r < h)
    (rule : Rule (List α × Nat) (Option (Pivot α))) (hm : rule ∈ pivots keys l r)
    (j : List α × Nat) (hj : j ∈ rule.children) : j.2 < h := by
  simp only [pivots, List.mem_map] at hm
  obtain ⟨⟨key, k⟩, _, rfl⟩ := hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> assumption

def treeRules (avl : Bool) (i : List α × Nat) : List (Rule (List α × Nat) (Option (Pivot α))) :=
  match i.2 with
  | 0 => [⟨none, 0, []⟩]
  | 1 => pivots i.1 0 0
  | h + 2 => pivots i.1 (h + 1) (h + 1) ++
      if avl then pivots i.1 (h + 1) h ++ pivots i.1 h (h + 1) else []

def trees (α : Type) (avl : Bool) : System (List α × Nat) (Option (Pivot α)) where
  rules := treeRules avl
  rank := Prod.snd
  decreases := by
    intro ⟨keys, h⟩ rule hm j hj
    cases h with
    | zero => simp [treeRules] at hm; subst rule; simp at hj
    | succ h =>
      cases h with
      | zero => exact pivots_decrease keys 0 0 1 (by omega) (by omega) rule hm j hj
      | succ h =>
        simp only [treeRules, List.mem_append] at hm
        rcases hm with hm | hm
        · exact pivots_decrease keys _ _ _ (by omega) (by omega) rule hm j hj
        · cases avl <;> simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
            List.mem_append] at hm
          rcases hm with hm | hm <;>
            exact pivots_decrease keys _ _ _ (by omega) (by omega) rule hm j hj

-- Width can refute a request irrespective of its size budget.
example : (trees String false).requirement (["a", "b", "c"], 3) = none := by decide
example : (trees String false).requirement (["a", "b", "c"], 2) = some 3 := by decide
example : (trees String true).requirement (["a", "b", "c", "d"], 3) = some 4 := by decide
example : (trees String false).requirement (["a", "b", "c", "d"], 3) = none := by decide

-- A minimal perfect tree must choose the middle key; the analysis retains that actual value.
example : ((trees String false).within (["a", "b", "c"], 2) 3).map
    (fun a => a.rule.choice.map Pivot.key) = [some "b"] := by decide

/-- A second domain: types and contexts, without numeric input arguments. -/
inductive Ty where
  | atom (name : String)
  | prod (left right : Ty)
  deriving Repr, DecidableEq

def Ty.rank : Ty → Nat
  | .atom _ => 0
  | .prod a b => 1 + a.rank + b.rank

def typing : System (List Ty × Ty) String where
  rules i := match i.2 with
    | .atom _ => if i.2 ∈ i.1 then [⟨"variable", 0, []⟩] else []
    | .prod a b => [⟨"pair", 1, [(i.1, a), (i.1, b)]⟩]
  rank i := i.2.rank
  decreases := by
    intro ⟨ctx, ty⟩ rule hm j hj
    cases ty with
    | atom n => split at hm <;> simp_all
    | prod a b =>
      simp only [List.mem_singleton] at hm
      subst rule
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp only [Ty.rank] <;> omega

example : typing.requirement ([.atom "A"], .prod (.atom "A") (.atom "A")) = some 1 := by decide
example : typing.requirement ([.atom "A"], .prod (.atom "A") (.atom "B")) = none := by decide

end RequirementsTest
