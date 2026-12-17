import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf
import Specimen.Correctness.FloorOf
set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.emitSound true
set_option specimen.richOutput false
set_option specimen.matchTrees true
set_option specimen.parallelProofs true
set_option specimen.parallelCodegen true
set_option specimen.plainBinds true
set_option specimen.completeAllSorts true

/-!
# Floors of a relation whose environment input a rule matches apart

`QT` and `LubQ` take a qualified type apart, and the derivation runs with the options the Cedar
generators use (match trees, parallel proofs).

`HE`'s rules match the environment `⟨⟨l⟩, k⟩` apart and call `HE` at it rebuilt. The floor of such a
call and the floor at the environment itself are one quantity, which the proof must see as one.
-/
namespace FloorEta
structure M where
  l : List Nat
structure Env where
  m : M
  k : Nat
inductive Ty where
  | int | bool | pair (a b : Ty)
  deriving Repr, DecidableEq, Inhabited
inductive E where
  | lit (n : Nat) | tt | add (a b : E) | mkPair (a b : E) | fst (e : E)
  deriving Repr, Inhabited
inductive HE : Env → E → Ty → Prop where
  | lit (l : List Nat) (k n : Nat) : HE ⟨⟨l⟩, k⟩ (.lit n) .int
  | tt (l : List Nat) (k : Nat) : HE ⟨⟨l⟩, k⟩ .tt .bool
  | add (l : List Nat) (k : Nat) (a b : E) : HE ⟨⟨l⟩, k⟩ a .int → HE ⟨⟨l⟩, k⟩ b .int →
      HE ⟨⟨l⟩, k⟩ (.add a b) .int
  | pair (l : List Nat) (k : Nat) (a b : E) (ta tb : Ty) : HE ⟨⟨l⟩, k⟩ a ta → HE ⟨⟨l⟩, k⟩ b tb →
      HE ⟨⟨l⟩, k⟩ (.mkPair a b) (.pair ta tb)
  | fst (l : List Nat) (k : Nat) (e : E) (ta tb : Ty) : HE ⟨⟨l⟩, k⟩ e (.pair ta tb) →
      HE ⟨⟨l⟩, k⟩ (.fst e) ta
deriving instance Basalt.ArbitrarySized for Ty
derive_mutual generator (fun env t => ∃ e, HE env e t)

/-- a qualified type, whose rules' patterns take it apart: the floor's goal needs its cases -/
inductive Q where
  | optional (t : Ty)
  | required (t : Ty)
inductive QT : Q → Ty → Prop where
  | opt (t : Ty) : QT (.optional t) t
  | req (t : Ty) : QT (.required t) t
derive_mutual generator (fun q => ∃ t, QT q t)

inductive Lub : Ty → Ty → Ty → Prop where
  | refl (t : Ty) : Lub t t t
inductive LubQ : Q → Q → Q → Prop where
  | opt (t₁ t₂ t : Ty) : Lub t₁ t₂ t → LubQ (.optional t₁) (.optional t₂) (.optional t)
  | req (t₁ t₂ t : Ty) : Lub t₁ t₂ t → LubQ (.required t₁) (.required t₂) (.required t)
derive_mutual generator (fun q₂ => ∃ q₁ q₃, LubQ q₁ q₂ q₃)
end FloorEta

/-- info: 'FloorEta.specimen_gen_FloorEta_HE_1__SpecimenTest_Correctness_Suite_Floors_EtaEnv_FloorEta.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FloorEta.specimen_gen_FloorEta_HE_1__SpecimenTest_Correctness_Suite_Floors_EtaEnv_FloorEta.floorSound

/-- info: 'FloorEta.specimen_gen_FloorEta_QT_1__SpecimenTest_Correctness_Suite_Floors_EtaEnv_FloorEta.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FloorEta.specimen_gen_FloorEta_QT_1__SpecimenTest_Correctness_Suite_Floors_EtaEnv_FloorEta.floorSound

/-- info: 'FloorEta.specimen_gen_FloorEta_LubQ_0_2__SpecimenTest_Correctness_Suite_Floors_EtaEnv_FloorEta.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FloorEta.specimen_gen_FloorEta_LubQ_0_2__SpecimenTest_Correctness_Suite_Floors_EtaEnv_FloorEta.floorSound
