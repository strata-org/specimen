import SpecimenTest.Correctness.Suite.Prelude

/-! Premises on a natural number's bound (`i < n`, `i ≤ n`, `n ≤ i`, `n < i`) with no `TotalFor` in
scope: each mode draws the bounded value from Basalt's built-in producer for the bound
(`instBacktrackGenForNatLt`, `instEnumForNatLt`, …) rather than guessing it and checking, and every
law is proved. `BoundedIndex` is the same with `TotalFor` instances in scope. -/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace Suite.BoundedBuiltin

inductive PickAt : List Nat → Nat → List Nat → Prop where
  | none : ∀ xs, PickAt xs 0 []
  | head : ∀ x xs, PickAt (x :: xs) 1 [x]
  | tail : ∀ x xs i ps, PickAt xs (i + 1) ps → PickAt (x :: xs) (i + 2) ps

/-- An index below a bound, used again under `id`. -/
inductive GLt : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → GLt xs ps

/-- An index up to a bound. -/
inductive GLe : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i ≤ xs.length → PickAt xs (id i) ps → GLe xs ps

/-- A value above a bound, inclusive and strict. -/
inductive GGe : Nat → Nat → Prop where
  | mk : ∀ n i, n ≤ i → GGe n (id i)

inductive GGt : Nat → Nat → Prop where
  | mk : ∀ n i, n < i → GGt n (id i)

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun xs => ∃ ps, GLt xs ps), generator (fun xs => ∃ ps, GLe xs ps),
  generator (fun n => ∃ i, GGe n i), generator (fun n => ∃ i, GGt n i),
  enumerator (fun xs => ∃ ps, GLt xs ps), enumerator (fun xs => ∃ ps, GLe xs ps),
  checker (fun xs ps => GLt xs ps), checker (fun xs ps => GLe xs ps),
  checker (fun n i => GGe n i), checker (fun n i => GGt n i)

-- Each of the bounded relations' workers draws its bounded value from the built-in producer
-- (`BacktrackGenFor.gen`, `EnumFor.enum`, or a checker's `CheckerSearch.search` over it), and none
-- guesses it (an unconstrained draw, `CheckerSearchAll.search`).
/-- info: [(`GGe, true), (`GGt, true), (`GLe, true), (`GLt, true)] -/
#guard_msgs in
#eval show Lean.MetaM _ from do
  let env ← Lean.getEnv
  let rels := [`GGe, `GGt, `GLe, `GLt]
  rels.mapM fun r => do
    let ws := env.constants.map₂.toList.filterMap fun (n, c) =>
      if n.getPrefix == `Suite.BoundedBuiltin &&
          ((n.getString!.splitOn s!"_{r}_").length > 1 || (n.getString!.splitOn s!"_{r}__").length > 1) &&
          (n.getString!.startsWith "specimen_gen_" || n.getString!.startsWith "specimen_enum_" ||
            n.getString!.startsWith "specimen_check_") then c.value? else none
    let ok := !ws.isEmpty && ws.all fun v =>
      let cs := v.getUsedConstants
      (cs.contains ``BacktrackGenFor.gen || cs.contains ``EnumFor.enum ||
        cs.contains ``Specimen.CheckerSearch.search) &&
      !cs.contains ``Specimen.CheckerSearchAll.search && !cs.contains ``Basalt.ArbitrarySized.arbitrarySized
    return (r, ok)

#specimen_blocks
set_option specimen.parallelProofs true
#specimen_prove_sound
#specimen_prove_all_but []
#specimen_audit ""

end Suite.BoundedBuiltin
