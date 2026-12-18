import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf
import Specimen.Correctness.CheckSoundOf

/-!
# A generator that calls a total checker, its soundness deferred

`TotalCheckReplay` replays the proofs: the generator's soundness reads its check of `IsEven a` through the
checker's `DecOpt` instance, which runs the total worker (`specimen.preferTotal`): by that worker's law
`W.dec_iff`.
-/

namespace TotalCheckDeferTest

inductive IsEven : Nat → Prop where
  | zero : IsEven 0
  | step (n : Nat) : IsEven n → IsEven (n + 2)

/-- `a` is checked, `b` generated. -/
inductive Both : Nat → Nat → Prop where
  | mk (a b : Nat) : IsEven a → IsEven b → Both a b

set_option specimen.emitBasalt true
set_option specimen.emitTotal true
set_option specimen.preferTotal true
set_option specimen.emitSound true
set_option specimen.deferSound true
set_option specimen.richOutput false
set_option specimen.autoDeriveDeps true

derive_mutual generator (fun a => ∃ b, Both a b)

end TotalCheckDeferTest
