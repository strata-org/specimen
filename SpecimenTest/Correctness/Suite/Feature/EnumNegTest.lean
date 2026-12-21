import SpecimenTest.Correctness.Suite.Prelude

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.emitComplete true
set_option specimen.completeAllSorts true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.matchTrees true
set_option specimen.plainBinds true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option maxHeartbeats 4000000

/-!
# An enumerator whose rule searches a value its conclusion does not fix

`eqDiff` types `a == b` false when `a` and `b` have different entity types: in the mode that is
given the expression, the entity types are searched (`ValidT`), not read off the conclusion, and the
rule refutes `BothLit` and the types' equality. The enumerator is complete.
-/

namespace EnumNeg
inductive Ex | lit (n : Nat) | var (k : Nat) | eq (a b : Ex) deriving Repr, Inhabited, DecidableEq
inductive Ty | bool | ent (e : Nat) deriving Repr, Inhabited, DecidableEq
deriving instance Basalt.ArbitrarySized for Ty

inductive ValidT : List Nat → Nat → Prop where
  | here (e : Nat) (r : List Nat) : ValidT (e :: r) e
  | there (e e' : Nat) (r : List Nat) : ValidT r e → ValidT (e' :: r) e

inductive BothLit : Ex → Ex → Prop where
  | mk (m n : Nat) : BothLit (.lit m) (.lit n)

def isBothLit : Ex → Ex → Bool
  | .lit _, .lit _ => true
  | _, _ => false

theorem bothLit_iff {a b : Ex} : isBothLit a b = true ↔ BothLit a b := by
  constructor
  · intro h; cases a <;> cases b <;> simp_all [isBothLit] <;> exact .mk _ _
  · intro h; cases h; rfl

/-- A hand-written check, as Cedar's: `isBothLit`, with its laws. -/
instance (a b : Ex) : DecOpt (BothLit a b) where decOpt _ := .ok (isBothLit a b)

open Specimen.Correctness in
@[specimen_check] theorem bothLit_of_test {a b : Ex} : isBothLit a b = true → BothLit a b :=
  bothLit_iff.mp
open Specimen.Correctness in
@[specimen_check] theorem not_bothLit_of_test {a b : Ex} : (!isBothLit a b) = true → ¬ BothLit a b := by
  intro h hb; simp [bothLit_iff.mpr hb] at h
open Specimen.Correctness in
instance (a b : Ex) : DecOptCompleteAll (BothLit a b) := ⟨fun h _ => by
  show Except.ok (isBothLit a b) = _; rw [bothLit_iff.mpr h]⟩
open Specimen.Correctness in
instance (a b : Ex) : DecOptRefuteCompleteAll (BothLit a b) := ⟨fun h _ => by
  show Except.ok (isBothLit a b) = _
  cases hb : isBothLit a b
  · rfl
  · exact absurd (bothLit_iff.mp hb) h⟩

inductive HT : List Nat → Ex → Ty → Nat → Prop where
  | lit (env : List Nat) (n : Nat) : HT env (.lit n) .bool 0
  | var (env : List Nat) (k : Nat) : ValidT env k → HT env (.var k) (.ent k) 1
  | eqDiff (env : List Nat) (a b : Ex) (e₁ e₂ k₁ k₂ : Nat) : ValidT env e₁ → ValidT env e₂ → e₁ ≠ e₂ →
      HT env a (.ent e₁) k₁ → HT env b (.ent e₂) k₂ → ¬ BothLit a b → HT env (.eq a b) .bool 0
  | eqSame (env : List Nat) (a b : Ex) (e k₁ k₂ : Nat) : ValidT env e →
      HT env a (.ent e) k₁ → HT env b (.ent e) k₂ → HT env (.eq a b) .bool 1

derive_mutual enumerator (fun env x ty => ∃ k, HT env x ty k)
end EnumNeg

open EnumNeg in
#specimen_audit "EnumNeg"
