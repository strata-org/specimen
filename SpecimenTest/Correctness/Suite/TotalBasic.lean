import Specimen
import Specimen.Basalt

open Basalt

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal true
set_option specimen.reportTotal true

namespace Suite.TotalBasic

/-! A decidable premise, and a call on a rebuilt subterm (`y :: rest`). -/
inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

#guard decide (Sorted [1, 2, 2, 5])
#guard !decide (Sorted [1, 3, 2])

/-! Mutual. -/
mutual
inductive Ev : Nat → Prop where
  | zero : Ev 0
  | succ (n : Nat) : Od n → Ev (n + 1)
inductive Od : Nat → Prop where
  | succ (n : Nat) : Ev n → Od (n + 1)
end

derive_mutual checker (fun n => Ev n), checker (fun n => Od n)

#guard decide (Ev 10) && !decide (Ev 7) && decide (Od 7)

/-! Nested, mutual through a list of pairs, with a non-linear conclusion. -/
inductive Ty where
  | nat
  | name (s : String)
  | set (t : Ty)
  | record (fs : List (String × Ty))

mutual
inductive Compat : Ty → Ty → Prop where
  | nat : Compat .nat .nat
  | name (s : String) : Compat (.name s) (.name s)
  | set (t₁ t₂ : Ty) : Compat t₁ t₂ → Compat (.set t₁) (.set t₂)
  | record (r₁ r₂ : List (String × Ty)) : CompatR r₁ r₂ → Compat (.record r₁) (.record r₂)
inductive CompatR : List (String × Ty) → List (String × Ty) → Prop where
  | nil : CompatR [] []
  | cons (k : String) (t₁ t₂ : Ty) (r₁ r₂ : List (String × Ty)) :
      Compat t₁ t₂ → CompatR r₁ r₂ → CompatR ((k, t₁) :: r₁) ((k, t₂) :: r₂)
end

derive_mutual checker (fun a b => Compat a b), checker (fun a b => CompatR a b)

#guard decide (Compat (.record [("x", .set .nat)]) (.record [("x", .set .nat)]))
#guard !decide (Compat (.record [("x", .set .nat)]) (.record [("y", .set .nat)]))
#guard !decide (Compat (.name "a") (.name "b"))

/-! A negated decidable premise. -/
inductive Distinct : List Nat → Prop where
  | nil : Distinct []
  | cons (x : Nat) (xs : List Nat) : x ∉ xs → Distinct xs → Distinct (x :: xs)

derive_mutual checker (fun l => Distinct l)

#guard decide (Distinct [1, 2, 3]) && !decide (Distinct [1, 2, 1])

/-! Recursion through a one-constructor wrapper: well-founded, on `sizeOf`. -/
structure KV where
  kvs : List (Nat × Nat)

inductive Has : Nat → KV → Prop where
  | here (k v : Nat) (rest : List (Nat × Nat)) : Has k ⟨(k, v) :: rest⟩
  | there (k k' v : Nat) (rest : List (Nat × Nat)) : Has k ⟨rest⟩ → Has k ⟨(k', v) :: rest⟩

derive_mutual checker (fun k m => Has k m)

#guard decide (Has 3 ⟨[(1, 0), (2, 0), (3, 0)]⟩) && !decide (Has 4 ⟨[(1, 0), (2, 0), (3, 0)]⟩)

/-! A type parameter. -/
inductive Mem {α : Type} : α → List α → Prop where
  | head (x : α) (xs : List α) : Mem x (x :: xs)
  | tail (x y : α) (xs : List α) : Mem x xs → Mem x (y :: xs)

derive_mutual checker (fun α x l => @Mem α x l)

#guard decide (Mem 3 [1, 2, 3]) && !decide (Mem "d" ["a", "b"])

/-! An enumerator: a lookup through the wrapper, its output the value found. -/
inductive Lookup : Nat → KV → Nat → Prop where
  | here (k v : Nat) (rest : List (Nat × Nat)) : Lookup k ⟨(k, v) :: rest⟩ v
  | there (k k' v v' : Nat) (rest : List (Nat × Nat)) :
      Lookup k ⟨rest⟩ v → Lookup k ⟨(k', v') :: rest⟩ v

derive_mutual enumerator (fun k m => ∃ v, Lookup k m v)

#guard decide (∃ v, Lookup 2 ⟨[(1, 5), (2, 7)]⟩ v) && !decide (∃ v, Lookup 3 ⟨[(1, 5), (2, 7)]⟩ v)
-- the same program, listing its values
#guard Specimen.TotalFor.all (P := (Lookup 1 ⟨[(1, 5), (2, 7), (1, 9)]⟩ ·)) == [5, 9]

/-! A checker that searches with it. -/
inductive PosAt : Nat → KV → Prop where
  | mk (k v : Nat) (m : KV) : Lookup k m v → 0 < v → PosAt k m

derive_mutual checker (fun k m => PosAt k m)

#guard decide (PosAt 2 ⟨[(1, 0), (2, 7)]⟩) && !decide (PosAt 1 ⟨[(1, 0), (2, 7)]⟩)
-- a later binding of the key: the search must go past the first
#guard decide (PosAt 1 ⟨[(1, 0), (1, 3)]⟩)

/-! A premise with hand-written instances: a `Decidable` makes it total, a `DecOpt` alone would not. -/
inductive InL : Nat → List Nat → Prop where
  | head (x : Nat) (xs : List Nat) : InL x (x :: xs)
  | tail (x y : Nat) (xs : List Nat) : InL x xs → InL x (y :: xs)

instance : DecOpt (InL x l) := ⟨fun _ => .ok (l.contains x)⟩

theorem inL_iff {x : Nat} {l : List Nat} : InL x l ↔ x ∈ l := by
  constructor
  · intro h; induction h <;> simp_all
  · intro h
    induction l with
    | nil => simp at h
    | cons y ys ih =>
      by_cases hxy : x = y
      · subst hxy; exact .head _ _
      · exact .tail _ _ _ (ih (by simp_all))

instance : Decidable (InL x l) := decidable_of_iff _ inL_iff.symm

inductive Both : Nat → List Nat → List Nat → Prop where
  | mk (x : Nat) (l₁ l₂ : List Nat) : InL x l₁ → InL x l₂ → Both x l₁ l₂

derive_mutual checker (fun x l₁ l₂ => Both x l₁ l₂)

#guard decide (Both 2 [1, 2] [2]) && !decide (Both 1 [1, 2] [2])

/-! Several outputs: an enumerator of a map's entries, and a search for a pair. -/
inductive Entry : KV → Nat → Nat → Prop where
  | here (k v : Nat) (rest : List (Nat × Nat)) : Entry ⟨(k, v) :: rest⟩ k v
  | there (k v : Nat) (kv : Nat × Nat) (rest : List (Nat × Nat)) : Entry ⟨rest⟩ k v → Entry ⟨kv :: rest⟩ k v

derive_mutual enumerator (fun m => ∃ k v, Entry m k v)

#guard Specimen.TotalFor.all (P := fun p : Nat × Nat => Entry ⟨[(1, 5), (2, 7)]⟩ p.1 p.2) == [(1, 5), (2, 7)]

inductive SomeBig : KV → Prop where
  | mk (m : KV) (k v : Nat) : Entry m k v → k < v → SomeBig m

derive_mutual checker (fun m => SomeBig m)

#guard decide (SomeBig ⟨[(5, 1), (2, 3)]⟩) && !decide (SomeBig ⟨[(5, 1), (4, 3)]⟩)

/-! No input decreases on every call, but their sum does (`CapMerge`'s shape). -/
inductive Merge : List Nat → List Nat → List Nat → Prop where
  | nil : Merge [] [] []
  | left (x : Nat) (a b c : List Nat) : Merge a b c → Merge (x :: a) b (x :: c)
  | right (y : Nat) (a b c : List Nat) : Merge a b c → Merge a (y :: b) (y :: c)

derive_mutual enumerator (fun a b => ∃ c, Merge a b c)

#guard decide (∃ c, Merge [1] [2] c)
#guard Specimen.TotalFor.all (P := (Merge [1] [2] ·)) == [[2, 1], [1, 2]]

/-- A lexicographic order: the second input grows when the first shrinks. -/
inductive Lex2 : List Nat → List Nat → Prop where
  | done (b : List Nat) : Lex2 [] b
  | outer (x : Nat) (a b : List Nat) : Lex2 a (x :: x :: b) → Lex2 (x :: a) b
  | inner (x : Nat) (a b : List Nat) : Lex2 (x :: a) b → Lex2 (x :: a) (x :: b)

derive_mutual checker (fun a b => Lex2 a b)

#guard decide (Lex2 [1, 2] [3])

/-! A universe-polymorphic relation. -/
inductive MemU {α : Type u} : α → List α → Prop where
  | head (x : α) (xs : List α) : MemU x (x :: xs)
  | tail (x y : α) (xs : List α) : MemU x xs → MemU x (y :: xs)

derive_mutual checker (fun α x l => @MemU α x l)

#guard decide (MemU 3 [1, 2, 3])

/-! A universe-polymorphic enumerator: its program at its relation's universe. -/
inductive LookupU {α : Type u} : String → List (String × α) → α → Prop where
  | here (k : String) (v : α) (rest : List (String × α)) : LookupU k ((k, v) :: rest) v
  | there (k k' : String) (v v' : α) (rest : List (String × α)) :
      k ≠ k' → LookupU k rest v → LookupU k ((k', v') :: rest) v

derive_mutual enumerator (fun α k l => ∃ v, @LookupU α k l v)

#guard Specimen.TotalFor.all (P := (LookupU "b" [("a", 1), ("b", 2)] ·)) == [2]
-- at `Type 1`
#guard (Specimen.TotalFor.all (P := (@LookupU (ULift.{1} Nat) "b" [("a", ⟨1⟩), ("b", ⟨2⟩)] ·))).map (·.down) == [2]

/-! A value drawn from a finite type: all of them searched (`AllValues`, derived). -/
inductive Color where
  | red | green | blue
  deriving DecidableEq

inductive Px where
  | mk (lit : Bool) (c : Color)
  | none
  deriving DecidableEq

deriving instance Basalt.ArbitrarySized for Color
deriving instance Basalt.ArbitrarySized for Px

inductive NotRed : Px → Prop where
  | mk (b : Bool) (c : Color) : c ≠ .red → NotRed (.mk b c)

derive_mutual enumerator (∃ p, NotRed p)

#guard decide (∃ p, NotRed p)
#guard (Specimen.TotalFor.all (P := (NotRed ·))).length == 4

/-! Fallback: a premise with a variable the conclusion does not determine. -/
inductive IsSquare : Nat → Prop where
  | mk (k : Nat) : IsSquare (k * k)

derive_mutual checker (fun n => IsSquare n)

-- The fuelled checker still answers; there is no total worker for it (checked below, with the laws).
#guard match DecOpt.decOpt (IsSquare 9) 20 with | .ok true => true | _ => false

/-! Recursion through a search's value: a node is checked through a sorted copy of its children.
    This terminates because sorting does not grow a list, by an inferred size summary of `SrtT`. -/
mutual
inductive Tr where
  | leaf : Nat → Tr
  | node : Kids → Tr
  deriving DecidableEq
inductive Kids where
  | nil : Kids
  | cons : Nat → Tr → Kids → Kids
  deriving DecidableEq
end

inductive InsT : Nat → Tr → Kids → Kids → Prop where
  | nil (k : Nat) (t : Tr) : InsT k t .nil (.cons k t .nil)
  | here (k : Nat) (t : Tr) (k' : Nat) (t' : Tr) (kts : Kids) :
    k ≤ k' → InsT k t (.cons k' t' kts) (.cons k t (.cons k' t' kts))
  | there (k : Nat) (t : Tr) (k' : Nat) (t' : Tr) (kts kts' : Kids) :
    k' < k → InsT k t kts kts' → InsT k t (.cons k' t' kts) (.cons k' t' kts')

inductive SrtT : Kids → Kids → Prop where
  | nil : SrtT .nil .nil
  | cons (k : Nat) (t : Tr) (kts kts' kts'' : Kids) :
    SrtT kts kts' → InsT k t kts' kts'' → SrtT (.cons k t kts) kts''

mutual
inductive Good : Tr → Prop where
  | leaf (n : Nat) : Good (.leaf n)
  | node (kts kts' : Kids) : SrtT kts kts' → GoodAll kts' → Good (.node kts)
inductive GoodAll : Kids → Prop where
  | nil : GoodAll .nil
  | cons (k : Nat) (t : Tr) (rest : Kids) : Good t → GoodAll rest → GoodAll (.cons k t rest)
end

derive_mutual checker (fun t => Good t), checker (fun l => GoodAll l)

#guard decide (Good (.node (.cons 2 (.leaf 1) (.cons 1 (.node (.cons 5 (.leaf 0) .nil)) .nil))))

end Suite.TotalBasic

/-! A `scoped derive_mutual`'s total instance is scoped too. -/
namespace Suite.TotalScoped

inductive Pos : Nat → Prop where
  | mk (n : Nat) : Pos (n + 1)

scoped derive_mutual checker (fun n => Pos n)

#guard decide (Pos 3) && !decide (Pos 0)

end Suite.TotalScoped

open Lean Meta Elab Command in
run_cmd do
  let env ← getEnv
  let some (_, i) := (Specimen.totalWorkers env).find? (·.2.rel == ``Suite.TotalScoped.Pos)
    | throwError "no total worker for Pos"
  unless i.visibility == .scoped `Suite.TotalScoped do throwError "Pos's total worker is {repr i.visibility}"
  if (← liftTermElabM <| synthInstance? (mkApp (mkConst ``Decidable) (mkApp (mkConst ``Suite.TotalScoped.Pos)
      (mkNatLit 3)))).isSome then
    throwError "Pos's total instance is visible outside its namespace"

/-! Every law is axiom-clean, and there is one per total worker. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let laws := env.constants.toList.filterMap fun (n, _) =>
    if n.getPrefix.getPrefix == `Suite.TotalBasic && (n.getString! == "dec_iff" || n.getString! == "run_holds")
    then some n else none
  let totals := (Specimen.totalWorkers env).filter (·.1.getPrefix.getPrefix == `Suite.TotalBasic)
  unless laws.length == totals.size && totals.size ≥ 18 do
    throwError "expected one law per total worker, got {laws.length} laws for {totals.map (·.1)}"
  if totals.any (·.2.rel == ``Suite.TotalBasic.IsSquare) then
    throwError "IsSquare has a total worker, though its premise's variable is not determined"
  for n in laws do
    let axs ← Lean.collectAxioms n
    unless axs.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do
      throwError "{n} depends on {axs}"

/-! Which modes got a total worker: exactly these. A mode that falls back, for any reason, drops out of
    the list (`IsSquare` is not in it on purpose); the reports under `specimen.reportTotal` say why. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ts := (Specimen.totalWorkers env).filter (·.1.getPrefix.getPrefix == `Suite.TotalBasic)
  let got := (ts.toList.map fun (_, i) =>
    s!"{i.rel.componentsRev.head!} {i.outs} {if i.sort == .Enumerator then "enumerator" else "checker"}").mergeSort (· ≤ ·)
  let expected := ["Both [] checker", "Compat [] checker", "CompatR [] checker", "Distinct [] checker",
    "Entry [1, 2] enumerator", "Ev [] checker", "Good [] checker", "GoodAll [] checker", "Has [] checker",
    "InsT [3] enumerator", "Lex2 [] checker", "Lookup [2] enumerator", "LookupU [3] enumerator",
    "Mem [] checker", "MemU [] checker", "Merge [2] enumerator", "NotRed [0] enumerator", "Od [] checker",
    "PosAt [] checker", "SomeBig [] checker", "Sorted [] checker", "SrtT [1] enumerator"]
  unless got == expected do
    throwError "the modes with a total worker changed:\n{got}\nexpected\n{expected}"
