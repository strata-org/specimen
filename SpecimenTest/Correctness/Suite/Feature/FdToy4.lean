import SpecimenTest.Correctness.Suite.Prelude
import Specimen.Correctness.Workers

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.emitComplete true
set_option specimen.deferComplete true
set_option specimen.parallelProofs true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.deferSound true
set_option specimen.completeAllSorts true
set_option specimen.richOutput false
set_option specimen.fundep true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option maxHeartbeats 4000000

namespace FdToy4

inductive Ty | bool | int | set (t : Ty) deriving DecidableEq, Repr, Inhabited
inductive Ex | tru | emp | cAll (a b : Ex) deriving DecidableEq, Repr, Inhabited

deriving instance Basalt.ArbitrarySized for Ex

inductive Lub : Ty → Ty → Ty → Prop
  | refl : ∀ t, Lub t t t

inductive HT : Ex → Ty → Nat → Prop
  | tru : HT .tru .bool 1
  | emp : HT .emp (.set .int) 0
  | cAll : ∀ a b t₁ t₂ t k₁ k₂, HT a (.set t₁) k₁ → HT b (.set t₂) k₂ → Lub t₁ t₂ t →
      HT (.cAll a b) .bool (k₁ + k₂)

@[specimen_fundep] theorem ht_unique {e : Ex} {t₁ t₂ : Ty} {k₁ k₂ : Nat} :
    HT e t₁ k₁ → HT e t₂ k₂ → t₁ = t₂ ∧ k₁ = k₂ := by
  intro h1
  induction h1 generalizing t₂ k₂ <;> intro h2 <;> cases h2 <;> grind

derive_mutual
  generator (fun e ty => ∃ k, HT e ty k),
  checker (fun e ty k => HT e ty k)

#specimen_prove_sound
set_option trace.specimen.reach true in
#specimen_prove_all_but []
#specimen_audit ""

end FdToy4
