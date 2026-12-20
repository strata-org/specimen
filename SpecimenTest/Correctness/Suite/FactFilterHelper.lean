import SpecimenTest.Correctness.Suite.Prelude

/-! The tagged facts a soundness proof is given are those about producer instances its workers reach
(`relevantTaggedFacts`). Here the hand-written instance reaches Basalt's built-in one through a helper
definition, whose type is a producer class, so the walk follows it: `relevantTaggedFacts` includes the
built-in instance's facts, and the proof is given them. (Soundness is also proved if the walk missed
them, since the proof is then tried again with every tagged fact; the check of `relevantTaggedFacts`
below is what notices the walk missing.) Completeness, which this relation does not ask for here, has
its own walk. -/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace Suite.FactFilterHelper

/-- Defined as Basalt's: the derived code calls it, and the laws it has are the built-in's. -/
def helperLtGen (n : Nat) : BacktrackGenFor Nat (fun x => x < n) := instBacktrackGenForNatLt
def helperLt (n : Nat) : EnumFor Nat (fun x => x < n) := instEnumForNatLt
instance (priority := high) aliasLtGen (n : Nat) : BacktrackGenFor Nat (fun x => x < n) := helperLtGen n
instance (priority := high) aliasLt (n : Nat) : EnumFor Nat (fun x => x < n) := helperLt n

inductive PickAt : List Nat → Nat → List Nat → Prop where
  | none : ∀ xs, PickAt xs 0 []
  | head : ∀ x xs, PickAt (x :: xs) 1 [x]
  | tail : ∀ x xs i ps, PickAt xs (i + 1) ps → PickAt (x :: xs) (i + 2) ps

inductive GLt : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → GLt xs ps

set_option specimen.emitSound true in
set_option specimen.deferSound true in
set_option specimen.plainBinds true in
derive_mutual generator (fun xs => ∃ ps, GLt xs ps), checker (fun xs ps => GLt xs ps)

-- The derived code calls the aliases.
/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM _ from do
  let env ← Lean.getEnv
  let ws := env.constants.map₂.toList.filterMap fun (n, c) =>
    if n.getPrefix == `Suite.FactFilterHelper && (n.getString!.splitOn "_GLt_").length > 1 then c.value? else none
  return !ws.isEmpty && ws.all fun v =>
    v.getUsedConstants.contains ``aliasLtGen || v.getUsedConstants.contains ``aliasLt

-- The facts the filter keeps include those of the built-in instance the aliases reach through the
-- helpers: it follows a helper definition between two producer instances.
/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let env ← Lean.getEnv
  let ws := (env.constants.map₂.toList.filterMap fun (n, _) =>
    if n.getPrefix == `Suite.FactFilterHelper && (n.getString!.splitOn "_GLt_").length > 1 then some n else none).toArray
  let relevant ← relevantTaggedFacts ws
  let builtin ← (specimenSoundExt.getState env).toArray.filterM fun f => do
    return (← factProducerInstances f).contains ``instBacktrackGenForNatLt
  return !ws.isEmpty && !builtin.isEmpty && builtin.all relevant.contains

#specimen_blocks
set_option specimen.parallelProofs true
#specimen_prove_sound
#specimen_prove_all_but []
#specimen_audit ""

end Suite.FactFilterHelper
