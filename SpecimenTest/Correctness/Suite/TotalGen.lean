import Specimen.Correctness.FloorOf
import SpecimenTest.Correctness.Suite.Prelude

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal true
set_option specimen.preferTotal true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.reportTotal true

namespace Suite.TotalGen
inductive type where
  | Nat : type
  | Fun : type → type → type
  deriving Repr, BEq, DecidableEq
inductive term where
  | Const : Nat → term
  | Add : term → term → term
  | Var : Nat → term
  | App : term → term → term
  | Abs : type → term → term
  deriving Repr
deriving instance Basalt.ArbitrarySized for type
instance : ArbitrarySizedComplete type := ⟨by arbitrary_complete⟩
instance : ArbitrarySizedSearch type := ⟨by arbitrary_search_derived⟩
instance : ArbitrarySizedHits type := ⟨by arbitrary_hits_derived⟩
inductive lookup : List type -> Nat -> type -> Prop where
  | Now : forall τ Γ, lookup (τ :: Γ) .zero τ
  | Later : forall τ τ' n Γ, lookup Γ n τ -> lookup (τ' :: Γ) (.succ n) τ
inductive typing: List type → term → type → Prop where
| TConst : ∀ Γ n, typing Γ (.Const n) .Nat
| TAdd: ∀ Γ e1 e2, typing Γ e1 .Nat → typing Γ e2 .Nat → typing Γ (.Add e1 e2) .Nat
| TAbs: ∀ Γ e τ1 τ2, typing (τ1::Γ) e τ2 → typing Γ (.Abs τ1 e) (.Fun τ1 τ2)
| TVar: ∀ Γ x τ, lookup Γ x τ → typing Γ (.Var x) τ
| TApp: ∀ Γ e1 e2 τ1 τ2, typing Γ e2 τ1 → typing Γ e1 (.Fun τ1 τ2) → typing Γ (.App e1 e2) τ2

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun Γ τ => ∃ (e : term), typing Γ e τ),
  generator (fun Γ τ => ∃ (x : Nat), lookup Γ x τ),
  generator (fun Γ x => ∃ (τ : type), lookup Γ x τ),
  checker (fun Γ e τ => typing Γ e τ)

#specimen_audit ""

/-! A premise choosing two values (`k` and `v` in `Entry m k v`), drawn as a pair from its total
    producer. -/
structure KV where
  kvs : List (Nat × Nat)

inductive Entry : KV → Nat → Nat → Prop where
  | here (k v : Nat) (rest : List (Nat × Nat)) : Entry ⟨(k, v) :: rest⟩ k v
  | there (k v : Nat) (kv : Nat × Nat) (rest : List (Nat × Nat)) : Entry ⟨rest⟩ k v → Entry ⟨kv :: rest⟩ k v

inductive SumOf : KV → Nat → Prop where
  | mk (m : KV) (k v : Nat) : Entry m k v → SumOf m (k + v)

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
derive_mutual generator (fun m => ∃ n, SumOf m n)

/-! A hand-written total producer, reached by a derived generator through the adapter
    `instBacktrackGenForOfTotal`. -/
inductive Small : Nat → Prop where
  | one : Small 1
  | two : Small 2

instance : Specimen.TotalFor Nat Small where
  run := Specimen.Total.orElse (pure 1) (pure 2)
  run_holds Q := by
    simp only [Specimen.Total.holds_orElse, Specimen.LawfulHolds.holds_pure]
    exact ⟨fun h => h.elim (fun h => ⟨1, .one, h⟩) (fun h => ⟨2, .two, h⟩),
      fun ⟨x, hx, h⟩ => by cases hx <;> simp_all⟩

inductive Twice : Nat → Prop where
  | mk (n : Nat) : Small n → Twice (n + n)

set_option specimen.preferTotal false in
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
derive_mutual generator (∃ n, Twice n)

end Suite.TotalGen

/-! `Twice`'s and `SumOf`'s laws are axiom-clean, and `SumOf` draws its pair from the total producer. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (t, _) := env.constants.map₂.toList.find? fun (n, _) =>
      (`Suite.TotalGen).isPrefixOf n && n.getString!.startsWith "specimen_gen_Suite_TotalGen_Twice"
    | throwError "no Twice worker"
  for l in [t ++ `sound, t ++ `complete] do
    unless env.contains l do throwError "{l} not proved"
    let axs ← Lean.collectAxioms l
    unless axs.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{l} depends on {axs}"
  let some (n, _) := env.constants.map₂.toList.find? fun (n, _) =>
      (`Suite.TotalGen).isPrefixOf n && n.getString!.startsWith "specimen_gen_Suite_TotalGen_SumOf_1"
    | throwError "no SumOf worker"
  let uses (c : Name) : Bool := match env.find? c with
    | some ci => (ci.value?.bind (·.find? (·.isConstOf ``Specimen.TotalFor.run))).isSome
    | none => false
  unless uses n || uses (n ++ `_f) do
    throwError "SumOf's generator does not draw its pair from the total producer"
  for t in [n ++ `sound, n ++ `complete] do
    let axs ← Lean.collectAxioms t
    unless axs.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{t} depends on {axs}"

/-! The generator draws `Var`'s variable from `lookup`'s total producer, and its floor
    reads whether one has the type: a `Fun` type in an empty context costs an abstraction. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some (n, _) := env.constants.map₂.toList.find? fun (n, _) =>
      (`Suite.TotalGen).isPrefixOf n && n.getString!.startsWith "specimen_gen_Suite_TotalGen_typing_1"
    | throwError "no worker"
  let some ci := env.find? (n ++ `_f) | throwError "no worker body"
  unless (ci.value?.bind (·.find? (·.isConstOf ``Specimen.TotalFor.run))).isSome do
    throwError "the generator does not draw from the total producer"
  for t in [n ++ `floorSound, n ++ `sound, n ++ `complete] do
    let axs ← Lean.collectAxioms t
    unless axs.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{t} depends on {axs}"
  let fl := mkIdent (n ++ `floor)
  elabCommand (← `(command| #guard ($fl [] (Suite.TotalGen.type.Fun .Nat .Nat),
    $fl [.Fun .Nat .Nat] (Suite.TotalGen.type.Fun .Nat .Nat)) == (1, 0)))
