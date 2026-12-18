import SpecimenTest.Correctness.Suite.Prelude

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal true
set_option specimen.preferTotal true

/-! A generator's total worker names what it draws after the relation's argument, not the constructor's
    field. When the field is a parameter (Lean promotes `c` and `n` of `HasColor` to parameters, as every
    constructor has them alike), the pattern cannot bind it, and the proof referred to a name not bound.
    The derivation now succeeds, with no warning that Lean rejected every candidate, and the mode has a
    total worker. -/
namespace Suite.TotalGenParams

inductive Color where
  | red | green
  deriving DecidableEq

deriving instance Basalt.ArbitrarySized for Color

inductive HasColor : Color → Nat → Prop where
  | mk (c : Color) (n : Nat) : HasColor c n

inductive Painted : Nat → Prop where
  | mk (n : Nat) (c : Color) : HasColor c n → Painted n

-- no message at all: any warning (Lean rejected the total worker) fails the test
#guard_msgs (drop info) in
derive_mutual generator (fun n => ∃ c, HasColor c n)

#guard_msgs (drop info) in
derive_mutual generator (fun n => ∃ c, HasColor c n), generator (∃ n, Painted n)

/-! A relation over `Sort u` (`Eq`) has no total enumerator, since its values cannot live in
    `Gₘ : Type → Type`; that is reported under `specimen.reportTotal`, not a warning. -/
#guard_msgs (drop info) in
derive_mutual enumerator (fun a => ∃ b, Eq a b)

end Suite.TotalGenParams

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let totals := (Specimen.totalWorkers env).filter (·.2.rel == ``Suite.TotalGenParams.HasColor)
  unless totals.size == 1 do
    throwError "expected a total worker for HasColor, got {totals.map (·.1)}"
  if (Specimen.totalWorkers env).any (·.2.rel == ``Eq) then
    throwError "Eq has a total enumerator"
