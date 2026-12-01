import SpecimenTest.Correctness.Suite.Prelude

/-! The tagged facts a soundness proof is given are those about producer instances its workers reach
(`relevantTaggedFacts`): here through a hand-written instance defined as Basalt's built-in one, whose
laws must be kept. -/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace Suite.FactFilter

/-- Defined as Basalt's: the derived code calls it, and the laws it has are the built-in's. -/
instance (priority := high) aliasLtGen (n : Nat) : BacktrackGenFor Nat (fun x => x < n) :=
  instBacktrackGenForNatLt
instance (priority := high) aliasLt (n : Nat) : EnumFor Nat (fun x => x < n) := instEnumForNatLt

inductive PickAt : List Nat → Nat → List Nat → Prop where
  | none : ∀ xs, PickAt xs 0 []
  | head : ∀ x xs, PickAt (x :: xs) 1 [x]
  | tail : ∀ x xs i ps, PickAt xs (i + 1) ps → PickAt (x :: xs) (i + 2) ps

inductive GLt : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → GLt xs ps

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun xs => ∃ ps, GLt xs ps), checker (fun xs ps => GLt xs ps)

-- The derived code calls the aliases.
/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM _ from do
  let env ← Lean.getEnv
  let ws := env.constants.map₂.toList.filterMap fun (n, c) =>
    if n.getPrefix == `Suite.FactFilter && (n.getString!.splitOn "_GLt_").length > 1 then c.value? else none
  return !ws.isEmpty && ws.all fun v =>
    v.getUsedConstants.contains ``aliasLtGen || v.getUsedConstants.contains ``aliasLt

#specimen_blocks
set_option specimen.parallelProofs true
#specimen_prove_sound
#specimen_prove_all_but []
#specimen_audit ""

end Suite.FactFilter
