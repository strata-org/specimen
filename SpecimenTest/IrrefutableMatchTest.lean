import Specimen
import Specimen.Basalt

/-!
# A pattern that matches every value gets no failure arm

A schedule's `Match` step tests an input against a constructor pattern and fails otherwise. For a
one-constructor structure the pattern matches every value, so the failure arm after it is redundant,
and Lean rejects a redundant `| _ => …` alternative. Each derivation below matches on `Tagged`, which
has one constructor; before the fix every one of them failed to elaborate. `Pick` matches on a
two-constructor type, where the failure arm is still needed, so it pins that the fix stays out of the
refutable case.
-/

open Plausible

namespace IrrefutableMatchTest

structure Tagged where
  tag : Nat
  n : Nat

/-- Every `Tagged` value: the checker's pattern is irrefutable. -/
inductive Inner : Tagged → Prop where
  | mk : ∀ s n, Inner ⟨s, n⟩

/-- A premise after the irrefutable match, so the match is not the whole body. -/
inductive Pos : Tagged → Prop where
  | mk : ∀ s n, 0 < n → Pos ⟨s, n⟩

/-- An input of `Tagged` type to a generator, matched against its only constructor. -/
inductive TagSum : Tagged → Nat → Prop where
  | mk : ∀ s n, TagSum ⟨s, n⟩ (s + n)

/-- A two-constructor input: the match is refutable and keeps its failure arm. -/
inductive Pick : Option Nat → Nat → Prop where
  | some : ∀ n, Pick (.some n) n

#guard_msgs(warning, drop info) in
derive_checker (fun t => Inner t)

#guard_msgs(warning, drop info) in
derive_checker (fun t => Pos t)

#guard_msgs(warning, drop info) in
derive_generator (fun t => ∃ m, TagSum t m)

#guard_msgs(warning, drop info) in
derive_enumerator (fun t => ∃ m, TagSum t m)

#guard_msgs(warning, drop info) in
derive_checker (fun o n => Pick o n)

/-- A pair at a concrete type: its pattern `@Prod.mk Nat Nat a b` carries the type arguments, which
match every value too. -/
inductive Swap : Nat × Nat → Nat × Nat → Prop where
  | mk (a b : Nat) : Swap (a, b) (b, a)

#guard_msgs(drop info) in
derive_checker (fun p q => Swap p q)

#guard_msgs(drop info) in
derive_generator (fun p => ∃ q, Swap p q)

inductive UsesSwap : Nat × Nat → Nat → Prop where
  | mk (p : Nat × Nat) (a b : Nat) : Swap p (a, b) → UsesSwap p (a + b)

set_option specimen.autoDeriveDeps true in
set_option specimen.multiOutput true in
#guard_msgs(drop info) in
derive_mutual checker (fun p n => UsesSwap p n)

/-- info: [true, false] -/
#guard_msgs in
#eval [DecOpt.decOpt (Swap (1, 2) (2, 1)) 5, DecOpt.decOpt (Swap (1, 2) (1, 2)) 5].map
  fun r => match r with | .ok b => b | .error _ => true

-- (an error is its own answer, so `Pos ⟨1, 0⟩`'s `false` is a refutation, not a budget run out)
/-- info: ["true", "true", "false"] -/
#guard_msgs in
#eval [DecOpt.decOpt (Inner ⟨1, 2⟩) 5, DecOpt.decOpt (Pos ⟨1, 2⟩) 5, DecOpt.decOpt (Pos ⟨1, 0⟩) 5].map
  fun r => match r with | .ok b => toString b | .error _ => "error"

/-- info: [true, false] -/
#guard_msgs in
#eval [DecOpt.decOpt (Pick (.some 3) 3) 5, DecOpt.decOpt (Pick .none 3) 5].map
  fun r => match r with | .ok b => b | .error _ => true

-- Dropping the arm leaves `TagSum`'s generator and enumerator producing `s + n`, and only it.
#eval show IO Unit from do
  for _ in [0:10] do
    let m ← Plausible.Gen.run (ArbitrarySizedSuchThat.arbitrarySizedST (P := fun m => TagSum ⟨1, 2⟩ m) 5) 5
    unless m == 3 do throw <| IO.userError s!"TagSum's generator produced {m}"

/-- info: [3] -/
#guard_msgs in
#eval ((EnumSizedSuchThat.enumSizedST (P := fun m => TagSum ⟨1, 2⟩ m) 5).run 5).toList.filterMap
  fun r => match r with | .ok m => some m | .error _ => none

/-! The same matches under `specimen.emitBasalt`, on copies of the relations (their instances would
otherwise sit beside the ones above). -/
namespace FlagOn

inductive Pos : Tagged → Prop where
  | mk : ∀ s n, 0 < n → Pos ⟨s, n⟩

inductive TagSum : Tagged → Nat → Prop where
  | mk : ∀ s n, TagSum ⟨s, n⟩ (s + n)

set_option specimen.emitBasalt true in
set_option specimen.multiOutput true in
#guard_msgs(drop info) in
derive_mutual checker (fun t => Pos t), generator (fun t => ∃ m, TagSum t m),
  enumerator (fun t => ∃ m, TagSum t m)

/-- info: ["true", "false"] -/
#guard_msgs in
#eval [DecOpt.decOpt (Pos ⟨1, 2⟩) 5, DecOpt.decOpt (Pos ⟨1, 0⟩) 5].map
  fun r => match r with | .ok b => toString b | .error _ => "error"

end FlagOn

end IrrefutableMatchTest
