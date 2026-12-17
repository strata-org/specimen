import SpecimenTest.Correctness.Suite.Prelude

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.deferSound true
set_option specimen.emitComplete true
set_option specimen.deferComplete true
set_option specimen.completeAllSorts true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true

/-! # Two replays: the first derivation, its soundness deferred (`ReplayTwoB`, `ReplayTwoC`) -/

namespace ReplayTwo
inductive Ty | nat | pair (a b : Ty) deriving Repr, DecidableEq, Inhabited
deriving instance Basalt.ArbitrarySized for Ty
inductive E | n (k : Nat) | p (a b : E) deriving Repr, Inhabited
inductive HT : E → Ty → Prop where
  | n (k : Nat) : HT (.n k) .nat
  | p (a b : E) (s t : Ty) : HT a s → HT b t → HT (.p a b) (.pair s t)
derive_mutual generator (fun t => ∃ e, HT e t)
end ReplayTwo
