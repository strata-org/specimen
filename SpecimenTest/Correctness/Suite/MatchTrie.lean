import SpecimenTest.Correctness.Suite.Prelude

/-! Match trees (`specimen.matchTrees`), each worker proved sound and complete: a split deeper than a
recursive rule's pattern (`IPT`), a structure's constructor (`KVT`, which the tree does not split
below the root, `trieNoStructures`, so its rules keep their flat lists), a rule matching an input the
tree already took apart (`LCR`), and rules differing only in an enumeration's value (`EA`). -/

open Basalt Specimen.Correctness
set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.matchTrees true

namespace IPT
inductive Ty where | ip | str | set (t : Ty)
  deriving DecidableEq, Repr
inductive IpTys : List Ty → Prop where
  | one : IpTys [.ip]
  | cons (tys : List Ty) : IpTys tys → IpTys (.ip :: tys)
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.completeAllSorts true in
set_option pp.proofs false in
derive_mutual checker (fun l => IpTys l)
end IPT

namespace KVT
structure KV where
  kvs : List (Nat × Nat)
inductive Lookup : Nat → KV → Nat → Prop where
  | here (k v : Nat) (rest : List (Nat × Nat)) : Lookup k ⟨(k, v) :: rest⟩ v
  | there (k k' v v' : Nat) (rest : List (Nat × Nat)) :
      k ≠ k' → Lookup k ⟨rest⟩ v → Lookup k ⟨(k', v') :: rest⟩ v
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
derive_mutual generator (fun k m => ∃ v, Lookup k m v)
end KVT

namespace LCR
inductive Q where | req (t : Nat) | opt (t : Nat)
inductive Rec : List (String × Q) → List (String × Q) → Prop where
  | nil : Rec [] []
  | consReq (k : String) (t₁ t₂ : Nat) (r₁ r₂ : List (String × Q)) : t₁ ≤ t₂ → Rec r₁ r₂ →
      Rec ((k, .req t₁) :: r₁) ((k, .req t₂) :: r₂)
  | consOpt (k : String) (t₁ t₂ : Nat) (r₁ r₂ : List (String × Q)) : t₁ ≤ t₂ → Rec r₁ r₂ →
      Rec ((k, .opt t₁) :: r₁) ((k, .opt t₂) :: r₂)
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.completeAllSorts true in
derive_mutual checker (fun a b => Rec a b)
end LCR

namespace EA
inductive Mode where | flat | sparse
  deriving DecidableEq
inductive Out : Mode → Bool → Nat → List Nat → Prop where
  | sparseT : ∀ k, Out .sparse true k []
  | sparseOne : ∀ k, Out .sparse true k [k]
  | flatT : ∀ k, Out .flat true k []
  | flatF : ∀ k, Out .flat false k []
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
derive_mutual generator (fun m b k => ∃ ps, Out m b k ps)
end EA

/-! Every worker has the laws its derivation asked for, and every law is axiom-clean. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for ns in [`IPT, `KVT, `LCR, `EA] do
    let ws := (Specimen.derivedWorkers env).filterMap fun (w, _) => if ns.isPrefixOf w then some w else none
    if ws.isEmpty then throwError "{ns}: no derived workers"
    let missing := missingLaws env ws false ++ missingLaws env ws true
    unless missing.isEmpty do throwError "{ns}: laws missing: {missing}"
  let laws := env.constants.toList.filterMap fun (n, _) =>
    if [`IPT, `KVT, `LCR, `EA].any (·.isPrefixOf n) &&
      ["sound", "complete", "checkSound"].contains n.getString! then some n else none
  unless laws.length ≥ 4 do throwError "expected laws, got {laws}"
  for n in laws do
    let axs ← Lean.collectAxioms n
    unless axs.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{n} depends on {axs}"
