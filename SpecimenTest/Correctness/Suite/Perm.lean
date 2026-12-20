import SpecimenTest.Correctness.Suite.Prelude

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace Suite.Perm
inductive Permutation : List Nat → List Nat → Prop where
  | PermNil : Permutation [] []
  | PermSkip : ∀ (x : Nat) (l l' : List Nat), Permutation l l' → Permutation (x :: l) (x :: l')
  | PermSwap : ∀ (x y : Nat) (l : List Nat), Permutation (y :: x :: l) (x :: y :: l)
  | PermTrans : ∀ (l l' l'' : List Nat), Permutation l l' → Permutation l' l'' → Permutation l l''

-- Totality scoring changes the order of PermSwap's equality checks.
open Lean Elab Command Schedules in
run_cmd do
  let checkerKey : SpecKey := {
    inductiveName := ``Permutation
    outputIndices := []
    deriveSort := .Checker
  }
  let generatorKey : SpecKey := { checkerKey with outputIndices := [0], deriveSort := .Generator }
  for (total, expected) in [(false, [`x, `l, `y]), (true, [`l, `y, `x])] do
    let memo ← IO.mkRef ({} : Std.HashMap SpecKey MemoEntry)
    withScope (fun sc => { sc with opts := specimen.emitTotal.set sc.opts total }) do
      liftTermElabM do
        discard <| deriveBestInductiveSchedule generatorKey memo (provisionalInvention := false)
        discard <| deriveBestInductiveSchedule checkerKey memo (provisionalInvention := false)
    let some (.done entry) := (← memo.get)[checkerKey]? | throwError "no permutation checker"
    let some (_, (steps, _)) := entry.baseSchedules.find? (fun r => r.1 == ``Permutation.PermSwap)
      | throwError "no PermSwap schedule"
    let order := steps.filterMap fun
      | .Check (.NonRec (rel, [_, _, .Unknown rhs])) true => if rel == ``Eq then some rhs else none
      | _ => none
    unless order == expected do
      throwError "PermSwap equality order with emitTotal = {total}: {order}, expected {expected}"

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun l' => ∃ (l : List Nat), Permutation l l'),
  checker (fun l l' => Permutation l l')

#specimen_blocks
set_option specimen.parallelProofs true
#specimen_prove_sound
#specimen_prove_all_but []
#specimen_audit ""

end Suite.Perm
