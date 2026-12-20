import Specimen
import Specimen.Basalt

/-!
# Under `specimen.emitBasalt`, a dependency needs a `BacktrackGenFor`

A derived generator calls its sub-producers through `BacktrackGenFor` when Basalt emission is on. A
dependency that has only a hand-written Plausible `ArbitrarySizedSuchThat` instance therefore cannot
serve that call. The deriver derives the dependency instead, and warns which hand-written instance it
bypassed; a dependency with a `BacktrackGenFor` instance is used as is.
-/

open Plausible

set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps true

namespace BasaltDependencyLookupTest

inductive Op where | o0 | o1 | o2
  deriving Repr, DecidableEq, Inhabited

instance : Arbitrary Op where
  arbitrary := do
    let n ← Plausible.Gen.choose Nat 0 2 (by omega)
    pure (#[Op.o0, Op.o1, Op.o2].getD n.1 Op.o0)

deriving instance Basalt.ArbitrarySized for Op

inductive Differ : Op → Op → Prop where
  | mk : a ≠ b → Differ a b

/-- A hand-written Plausible producer only, with no `BacktrackGenFor` counterpart. -/
instance : ArbitrarySizedSuchThat (Op × Op) (fun (a, b) => Differ a b) where
  arbitrarySizedST _ := pure (.o1, .o2)

inductive Pair : Op × Op → Prop where
  | mk : Differ a b → Pair (a, b)

/-- warning: BasaltDependencyLookupTest.Differ has an `ArbitrarySizedSuchThat` instance but no
`BacktrackGenFor` instance, which code derived under `specimen.emitBasalt` calls. Deriving one
instead; to keep the hand-written generator, give it a `BacktrackGenFor` counterpart. -/
#guard_msgs(warning, drop info, whitespace := lax) in
derive_mutual (∃ p, Pair p)

example : BacktrackGenFor (Op × Op) (fun (a, b) => Differ a b) := inferInstance

/-- With a `BacktrackGenFor` counterpart the dependency is used as is, and nothing is reported. -/
inductive Same : Op → Op → Prop where
  | mk : Same a a

instance : BacktrackGenFor (Op × Op) (fun (a, b) => Same a b) where
  gen _ _ := pure (.o0, .o0)

inductive SamePair : Op × Op → Prop where
  | mk : Same a b → SamePair (a, b)

#guard_msgs(warning, drop info) in
derive_mutual (∃ p, SamePair p)

/-! ## A type parameter is bound as `Basalt.ArbitrarySized`

    A derived producer binds each of its type parameters with `Basalt.ArbitrarySized`. A hand-written
    producer that needs the stronger `Basalt.Arbitrary` of that parameter therefore cannot serve the call, and
    the dependency is derived instead. -/

inductive PolyDiffer {α : Type} : α → α → Prop where
  | mk : PolyDiffer a b

instance {α : Type} [Basalt.Arbitrary α] : BacktrackGenFor (α × α) (fun (a, b) => PolyDiffer a b) where
  gen _ _ := do let a ← Basalt.Arbitrary.arbitrary; pure (a, a)

inductive PolyPair {α : Type} : α × α → Prop where
  | mk : PolyDiffer a b → PolyPair (a, b)

-- Both relations are derived (`2 specs`): the hand-written producer is not used, and nothing fails to
-- synthesize at the call.
/-- info: derive_mutual: 2 specs in 2 components -/
#guard_msgs(info, warning, whitespace := lax) in
derive_mutual (fun (α : Type) => ∃ p, @PolyPair α p)

/-! ## The hand-written instance is the one used -/

/-- info: [(BasaltDependencyLookupTest.Op.o0, BasaltDependencyLookupTest.Op.o0)] -/
#guard_msgs in
#eval show IO _ from do
  let xs ← Gen.sampleWithSeed 40 (fun _ => ArbitrarySizedSuchThat.arbitrarySizedST (fun p => SamePair p) 6) 6 5
  return (xs.toList.filterMap id).eraseDups

/-! ## A root is not a bypass

    `Big` has only Plausible instances, and here it is the root: deriving it is what was asked for, so
    nothing is said. As a dependency, below, it is a bypass for the generator and the enumerator both. -/

inductive Big : Op → Prop where
  | mk : Big .o1

instance : ArbitrarySizedSuchThat Op (fun a => Big a) where
  arbitrarySizedST _ := pure .o1
instance : EnumSizedSuchThat Op (fun a => Big a) where
  enumSizedST _ := pure .o1

#guard_msgs(warning, drop info) in
derive_mutual (∃ a, Big a)

inductive UsesBig : Op → Prop where
  | mk : Big a → UsesBig a

/-- warning: BasaltDependencyLookupTest.Big has an `EnumSizedSuchThat` instance but no `EnumFor`
instance, which code derived under `specimen.emitBasalt` calls. Deriving one instead; to keep the
hand-written enumerator, give it a `EnumFor` counterpart. -/
#guard_msgs(warning, drop info, whitespace := lax) in
derive_mutual enumerator (∃ a, UsesBig a)

/-! ## An enumerator over a tuple of outputs

    The lookup builds the tuple's type with its universes inferred, so a hand-written
    `EnumSizedSuchThat (Op × Op) …` is found, and bypassed, like the single-output one. -/

inductive Differ2 : Op → Op → Prop where
  | mk : a ≠ b → Differ2 a b

instance : EnumSizedSuchThat (Op × Op) (fun (a, b) => Differ2 a b) where
  enumSizedST _ := pure (.o1, .o2)

inductive Pair2 : Op × Op → Prop where
  | mk : Differ2 a b → Pair2 (a, b)

-- This snapshot isolates the Basalt dependency warning.
set_option specimen.emitTotal false in
/-- warning: BasaltDependencyLookupTest.Differ2 has an `EnumSizedSuchThat` instance but no `EnumFor`
instance, which code derived under `specimen.emitBasalt` calls. Deriving one instead; to keep the
hand-written enumerator, give it a `EnumFor` counterpart. -/
#guard_msgs(warning, drop info, whitespace := lax) in
derive_mutual enumerator (∃ p, Pair2 p)

end BasaltDependencyLookupTest
