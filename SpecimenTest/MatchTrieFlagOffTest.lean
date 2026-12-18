import Specimen

/-!
# Match trees without Basalt emission

`specimen.matchTrees` joins the leading input matches into one `match`, and with `specimen.emitBasalt` off it
uses Plausible's combinators. Every other test of it sets `emitBasalt`. Here the same relation is derived in
two namespaces, with the option off and on, a checker, an enumerator and a generator each, and the two
are compared at runtime: the tree must not change which rules are tried. The enumerator and the generator
of `Count` take an input to split on, as `∃ l, IpTys l` (every index an output) has nothing to split.

`derive_mutual` is the only path `matchTrees` reaches; `derive_generator` and `derive_checker` ignore it.
-/

open Plausible

set_option specimen.emitBasalt false
set_option specimen.autoDeriveDeps true
set_option specimen.testSeed 20261216

inductive Ty where | ip | str | set (t : Ty)
  deriving DecidableEq, Repr

namespace MatchTrieFlagOffTest

namespace Flat
set_option specimen.matchTrees false
inductive IpTys : List Ty → Prop where
  | one : IpTys [.ip]
  | cons (tys : List Ty) : IpTys tys → IpTys (.ip :: tys)
inductive Count : List Ty → Nat → Prop where
  | nil : Count [] 0
  | ip (tys : List Ty) (n : Nat) : Count tys n → Count (.ip :: tys) (n + 1)
  | str (tys : List Ty) (n : Nat) : Count tys n → Count (.str :: tys) n
#guard_msgs(drop info) in
derive_mutual checker (fun l => IpTys l)
#guard_msgs(drop info) in
derive_mutual enumerator (∃ l, IpTys l)
#guard_msgs(drop info) in
derive_mutual generator (∃ l, IpTys l)
#guard_msgs(drop info) in
derive_mutual enumerator (fun l => ∃ n, Count l n)
#guard_msgs(drop info) in
derive_mutual generator (fun l => ∃ n, Count l n)
end Flat

namespace Tree
set_option specimen.matchTrees true
inductive IpTys : List Ty → Prop where
  | one : IpTys [.ip]
  | cons (tys : List Ty) : IpTys tys → IpTys (.ip :: tys)
inductive Count : List Ty → Nat → Prop where
  | nil : Count [] 0
  | ip (tys : List Ty) (n : Nat) : Count tys n → Count (.ip :: tys) (n + 1)
  | str (tys : List Ty) (n : Nat) : Count tys n → Count (.str :: tys) n
#guard_msgs(drop info) in
derive_mutual checker (fun l => IpTys l)
#guard_msgs(drop info) in
derive_mutual enumerator (∃ l, IpTys l)
#guard_msgs(drop info) in
derive_mutual generator (∃ l, IpTys l)
#guard_msgs(drop info) in
derive_mutual enumerator (fun l => ∃ n, Count l n)
#guard_msgs(drop info) in
derive_mutual generator (fun l => ∃ n, Count l n)
end Tree

def verdicts (f : List Ty → Except GenError Bool) : List String :=
  [[], [.ip], [.ip, .ip], [.str], [.ip, .str], [.ip, .ip, .ip, .ip]].map fun l =>
    match f l with | .ok true => "t" | .ok false => "f" | .error _ => "?"

-- the checker answers alike on inputs of every shape
/-- info: true -/
#guard_msgs in
#eval verdicts (fun l => DecOpt.decOpt (Flat.IpTys l) 10) == verdicts (fun l => DecOpt.decOpt (Tree.IpTys l) 10)

-- and answers `true` where it should
/-- info: ["f", "t", "t", "f", "f", "t"] -/
#guard_msgs in
#eval verdicts (fun l => DecOpt.decOpt (Tree.IpTys l) 10)

-- the enumerator lists the same values in the same order
/-- info: true -/
#guard_msgs in
#eval
  let flat := ((EnumSizedSuchThat.enumSizedST (P := fun l => Flat.IpTys l) 5).run 5).toList
  let tree := ((EnumSizedSuchThat.enumSizedST (P := fun l => Tree.IpTys l) 5).run 5).toList
  flat.length > 0 && (flat.map fun | .ok l => some l | _ => none) == (tree.map fun | .ok l => some l | _ => none)

-- the generator draws the same values from the same seed
/-- info: true -/
#guard_msgs in
#eval do
  let draw (g : Nat → Gen (List Ty)) := Gen.sampleWithSeed 30 g 5 7
  let flat ← draw fun n => ArbitrarySizedSuchThat.arbitrarySizedST (fun l => Flat.IpTys l) n
  let tree ← draw fun n => ArbitrarySizedSuchThat.arbitrarySizedST (fun l => Tree.IpTys l) n
  return (flat.filterMap id).size > 0 && flat == tree

-- the same for the producers that split on an input
/-- info: true -/
#guard_msgs in
#eval
  let ls : List (List Ty) := [[], [.ip], [.str], [.ip, .str, .ip], [.ip, .ip]]
  let flat := ls.map fun l => ((EnumSizedSuchThat.enumSizedST (P := fun n => Flat.Count l n) 5).run 5).toList.map
    fun | .ok n => some n | _ => none
  let tree := ls.map fun l => ((EnumSizedSuchThat.enumSizedST (P := fun n => Tree.Count l n) 5).run 5).toList.map
    fun | .ok n => some n | _ => none
  flat == tree && (flat.map List.length).all (· > 0)

/-- info: true -/
#guard_msgs in
#eval do
  let draw (g : Nat → Gen Nat) := Gen.sampleWithSeed 30 g 5 11
  let mut ok := true
  for l in ([[], [.ip], [.str], [.ip, .str, .ip], [.ip, .ip]] : List (List Ty)) do
    let flat ← draw fun n => ArbitrarySizedSuchThat.arbitrarySizedST (fun k => Flat.Count l k) n
    let tree ← draw fun n => ArbitrarySizedSuchThat.arbitrarySizedST (fun k => Tree.Count l k) n
    ok := ok && (flat.filterMap id).size > 0 && flat == tree
  return ok

-- the option has an effect, in each of the three modes: with the namespace taken out, the tree's workers
-- are not the flat ones
/-- info: [true, true, true] -/
#guard_msgs in
#eval show Lean.MetaM (List Bool) from do
  let env ← Lean.getEnv
  let has (n : Lean.Name) (s : String) := (n.toString.splitOn s).length > 1
  let workers (ns : String) (rel : String) (sort : String) : List String :=
    (env.constants.map₂.toList.filterMap fun (n, c) =>
      if has n ns && has n rel && has n sort then
        (c.value?.map fun v => ((toString v).replace "Flat" "NS").replace "Tree" "NS") else none).mergeSort
  let differs (rel sort : String) :=
    let flat := workers "MatchTrieFlagOffTest.Flat" rel sort
    let tree := workers "MatchTrieFlagOffTest.Tree" rel sort
    !flat.isEmpty && !tree.isEmpty && flat != tree
  return [differs "IpTys" "check", differs "Count" "enum", differs "Count" "gen"]

end MatchTrieFlagOffTest
