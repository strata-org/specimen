import Specimen
import Specimen.Basalt
import SpecimenTest.CommonDefinitions.BinaryTree

/-!
# A derived generator draws the same at `Sampler` as at `BasaltSampler`

`Specimen.SamplerAgreement` proves that each operation a derived generator is built from commutes with
reading a `Sampler` run as a `BasaltSampler` one. The agreement of a whole generator follows from
that, by induction over its (polymorphic) code. This test runs two derived generators at both monads,
from the same seeds and over a range of sizes, and compares what they draw: `Ev`, whose rules are
a base case and a recursive one, and `EvPair`, which draws through a dependency's generator.
-/

open Plausible Specimen

set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

namespace SamplerAgreementTest

inductive Ev : Nat → Prop where
  | zero : Ev 0
  | ss (n : Nat) : Ev n → Ev (n + 2)

/-- A relation that draws through a dependency's generator. -/
inductive EvPair : Nat → Nat → Prop where
  | mk (a b : Nat) : Ev a → Ev b → EvPair a b

#guard_msgs(drop info, drop warning) in
derive_mutual generator (∃ n, Ev n), generator (fun a => ∃ b, EvPair a b)

/-- Draws of a generator at one monad, for sizes 0 to 7 and seeds 0 to 24. -/
def draws {α : Type} (gen : Nat → Plausible.Gen α) : IO (List (Option α)) := do
  let mut out := []
  for size in [0:8] do
    for seed in [0:25] do
      out := out ++ (← Gen.sampleWithSeed 1 (fun _ => gen size) size seed).toList
  return out

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let sampler ← draws fun size =>
    Sampler.toPlausibleGen (BacktrackGenFor.gen (G := Sampler) (P := fun n => Ev n) size size)
  let basalt ← draws fun size =>
    BasaltSampler.toPlausibleGen (BacktrackGenFor.gen (G := BasaltSampler) (P := fun n => Ev n) size size)
  return (sampler.filterMap id).length > 0 && sampler == basalt

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let sampler ← draws fun size =>
    Sampler.toPlausibleGen (BacktrackGenFor.gen (G := Sampler) (P := fun b => EvPair 4 b) size size)
  let basalt ← draws fun size =>
    BasaltSampler.toPlausibleGen (BacktrackGenFor.gen (G := BasaltSampler) (P := fun b => EvPair 4 b) size size)
  return (sampler.filterMap id).length > 0 && sampler == basalt

end SamplerAgreementTest
