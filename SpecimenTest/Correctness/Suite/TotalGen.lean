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

/-- The same relation under `specimen.preferTotal`: the generator draws from the hand-written
    `TotalFor` itself. -/
inductive Twice2 : Nat → Prop where
  | mk (n : Nat) : Small n → Twice2 (n + n)

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
derive_mutual generator (∃ n, Twice2 n)

end Suite.TotalGen

/-! The laws of `Twice`, `Twice2` and `SumOf` are axiom-clean. `SumOf` and `Twice2` draw from the total
    producer (`TotalFor.run`), `Twice`, derived with `preferTotal false`, through the adapter. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let worker (rel : String) : CommandElabM Name := do
    let some (t, _) := env.constants.map₂.toList.find? fun (n, _) =>
        (`Suite.TotalGen).isPrefixOf n && n.getString!.startsWith s!"specimen_gen_Suite_TotalGen_{rel}_"
      | throwError "no {rel} worker"
    return t
  let mentions (c : Name) (what : Name) : Bool :=
    [c, c ++ `_f].any fun c => match env.find? c with
      | some ci => (ci.value?.bind (·.find? (·.isConstOf what))).isSome
      | none => false
  for rel in ["Twice", "Twice2", "SumOf"] do
    let n ← worker rel
    for l in [n ++ `sound, n ++ `complete] do
      unless env.contains l do throwError "{l} not proved"
      let axs ← Lean.collectAxioms l
      unless axs.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{l} depends on {axs}"
    let total := mentions n ``Specimen.TotalFor.run
    let adapter := mentions n `Specimen.Correctness.instBacktrackGenForOfTotal
    if rel == "Twice" then
      unless adapter do throwError "Twice's generator does not call the adapter"
      if total then throwError "Twice's generator draws from the total producer under preferTotal false"
    else
      unless total do throwError "{rel}'s generator does not draw from the total producer"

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

/-! A seeded run of generators that draw from total programs, at the sampler: they succeed at the sizes
    they should (`typing` needs size 1 for a `Fun`'s abstraction), and what they draw is valid. The
    proofs say nothing about the success rate, which the weights (at the fixed size
    `specimen.totalWeightSize`) set. -/
open Suite.TotalGen Specimen Plausible in
/-- Draws of a generator at one monad, for sizes 0 to 7 and seeds 0 to 24: (size, the drawn value). -/
def draws {α : Type} (gen : Nat → Plausible.Gen α) : IO (List (Nat × α)) := do
  let mut out := []
  for size in [0:8] do
    for seed in [0:25] do
      for x in (← Gen.sampleWithSeed 1 (fun _ => gen size) size seed).toList do
        if let some v := x then out := out ++ [(size, v)]
  return out

open Suite.TotalGen Specimen in
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let ds ← draws fun size => BasaltSampler.toPlausibleGen
    (BacktrackGenFor.gen (G := BasaltSampler) (P := fun e => typing [] e (.Fun .Nat .Nat)) size size)
  -- every draw is a term of the type, none succeeds at size 0, and all 25 do at each size from 1 to 7
  let valid := ds.all fun (_, e) => match DecOpt.decOpt (typing [] e (.Fun .Nat .Nat)) 20 with
    | .ok true => true | _ => false
  return valid && ds.length == 175 && (ds.filter (·.1 == 0)).isEmpty

open Suite.TotalGen Specimen in
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let ds ← draws fun size => BasaltSampler.toPlausibleGen
    (BacktrackGenFor.gen (G := BasaltSampler) (P := fun n => SumOf ⟨[(1, 2), (3, 4)]⟩ n) size size)
  -- `Entry` has two entries, of sums 3 and 7: both drawn
  let sums := ds.map (·.2)
  return ds.length == 200 && sums.contains 3 && sums.contains 7 && sums.all fun x => x == 3 || x == 7
