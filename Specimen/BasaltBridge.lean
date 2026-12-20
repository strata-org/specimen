import Specimen.Enum.BacktrackWith
import Specimen.Enum.Search
import Specimen.EnumeratorCombinators
import Basalt.OptionT
import Basalt.PlausibleGen
import Plausible.Arbitrary
import Plausible.ArbitraryFueled
import Specimen.ArbitrarySizedSuchThat
import Specimen.Enumerators
import Specimen.GeneratorCombinators
import Specimen.BasaltClasses
import Specimen.Sampler

/-!
# Running Basalt-derived generators through Specimen's Plausible machinery

Under `specimen.emitBasalt`, a derived generator is a `BacktrackGenFor` instance whose body is
polymorphic in its generator monad. Everything in Specimen that consumes generators — the `specimen` and
`specimen_test` tactics, `Plausible.Testable`, `ArbitrarySizedSuchThat.printSamples`, and every
derived generator emitted *without* the flag — looks up `ArbitrarySizedSuchThat` instead. This
module connects the two with one blanket instance, plus the equality leaves the Basalt path needs.

Import it through `Specimen.Basalt`.
-/

open Plausible

namespace Specimen

/-- The monad a Basalt-derived generator runs at under Plausible: a refutation is `none`, a failure
that is not one is a labelled `.error`, and `Specimen.Backtrack` retries past both. -/
abbrev BasaltSampler := ExceptT Exhaustion (OptionT Plausible.Gen)

/-- Run at `Plausible.Gen`, throwing `Gen.genericFailure` for a refutation and `Gen.outOfFuel` for a
labelled failure, so a caller that classifies Plausible's errors can still tell them apart. -/
def BasaltSampler.toPlausibleGen (x : BasaltSampler α) : Plausible.Gen α := do
  match ← x.run.run with
  | some (.ok a) => pure a
  | none => throw Plausible.Gen.genericFailure
  | some (.error _) => throw Plausible.Gen.outOfFuel

end Specimen

/-- A Basalt-derived generator runs as an `ArbitrarySizedSuchThat` by instantiating its generator monad
at `Specimen.Sampler`, the one-layer form of `Specimen.BasaltSampler` (the same runs:
`Specimen.SamplerAgreement`), and turning its failures into Plausible's errors. Its leaf size is
Plausible's ambient size, which is what a Plausible-path generator's unconstrained values read.

`priority := low`, so a hand-written or Plausible-path `ArbitrarySizedSuchThat` for the same relation
still wins; this only fills in where none exists.

The conversion squeezes the refuted/exhausted distinction into a thrown `GenError`, which Specimen
recovers from the message (`Gen.GenError.isInconclusive` treats Plausible's out-of-fuel error as
inconclusive). Inside the Basalt path the distinction is in the type; it becomes a string only here, at
the boundary. -/
instance (priority := low) {α : Type} {P : α → Prop} [BacktrackGenFor α P] :
    ArbitrarySizedSuchThat α P where
  arbitrarySizedST size := do
    (BacktrackGenFor.gen (P := P) (G := Specimen.Sampler) size (← Gen.getSize)).toPlausibleGen

/-- A Basalt unconstrained generator is a Plausible one at `Plausible.Gen`. Low priority, so a native
Plausible instance keeps winning and an existing test's distribution is unchanged. -/
instance (priority := low) [Basalt.Arbitrary α] : Plausible.Arbitrary α where
  arbitrary := Basalt.Arbitrary.arbitrary (G := Plausible.Gen)

/-- Plausible's own `ArbitraryFueled → Arbitrary` instance then takes the fuel from its size. -/
instance (priority := low) [Basalt.ArbitrarySized α] : Plausible.ArbitraryFueled α where
  arbitraryFueled n := Basalt.ArbitrarySized.arbitrarySized (G := Plausible.Gen) n

/-- The values `index i, …, index (n - 1)` of a set, as a lazy list in index order. A value is
computed only when the list is read that far, so a consumer that stops at its first success computes
no further values. The set's shape is computed already: its cardinality, and for a `bind` every
left-hand value, are known once the set is. -/
def Specimen.Finite.lazyValues (n : Nat) (index : Fin n → α) (i : Nat) : LazyList α :=
  if h : i < n then .lcons (index ⟨i, h⟩) (Thunk.mk fun _ => lazyValues n index (i + 1))
  else .lnil
termination_by n - i

/-- A Basalt-derived enumerator's run at `ExceptT Exhaustion Finite`, as the lazy list Specimen's
enumerator consumers read: each success, and each label as `Gen.outOfFuelError`, which a checker reads
as inconclusive, computed as they are read (`lazyValues`). An undefined run (an infinite one, as a draw
from a `Basalt.ArbitrarySized` instance that is not `SizeBounded` can be) is one inconclusive entry. -/
def Specimen.toEnumeratorEntries (x : Specimen.Finite (Except Specimen.Exhaustion α)) :
    LazyList (Except GenError α) :=
  match x with
  | .undef => LazyList.fromList [.error Gen.outOfFuelError]
  | .mk n index => (fun
      | .ok a => .ok a
      | .error _ => .error Gen.outOfFuelError) <$> Specimen.Finite.lazyValues n index 0

/-! ## What a derived checker asks of an enumeration

A checker asks whether some value an enumeration lists makes its continuation true. Under
`specimen.emitBasalt` it asks through these classes, which answer from the Basalt classes with
`Specimen.Search`, stopping at the first success, and fall back to Specimen's lazy-list enumerators
where only those exist. -/

/-- A checker's answer as a search reads it. -/
def Specimen.Verdict.ofCheck : Except GenError Bool → Specimen.Verdict
  | .ok true => .yes
  | .ok false => .no
  | .error _ => .unknown

/-- A search's answer as a checker reports it: undecided, or unfinished, is inconclusive. -/
def Specimen.Verdict.toCheck : Specimen.Verdict → Except GenError Bool
  | .yes => .ok true
  | .no => .ok false
  | .unknown | .undef => .error Gen.outOfFuelError

/-- A bounded search's answer as a checker reports it: finding no witness is inconclusive, since one
may lie beyond the budget. -/
def Specimen.Verdict.toCheckBounded : Specimen.Verdict → Except GenError Bool
  | .yes => .ok true
  | .no | .unknown | .undef => .error Gen.outOfFuelError

/-- `toCheckBounded` for a lazy-list search. -/
def Specimen.boundedCheck : Except GenError Bool → Except GenError Bool
  | .ok true => .ok true
  | .ok false => .error Gen.outOfFuelError
  | .error e => .error e

/-- Whether some value satisfying `P`, enumerated with these budgets, satisfies the continuation. -/
class Specimen.CheckerSearch (α : Type) (P : α → Prop) where
  search : (size leafSize : Nat) → (α → Except GenError Bool) → Except GenError Bool

/-- Marks `P`'s enumeration as exhaustive: it lists every witness at every size, so a search that finds
none refutes `P`. The law is `Specimen.Correctness.EnumExhaustive`; `#specimen_audit` reports a
marker without it. -/
class Specimen.SearchExhaustive (α : Type) (P : α → Prop) : Prop

/-- An exhaustive search's `no` is a refutation. -/
instance (priority := high) {α : Type} {P : α → Prop} [EnumFor α P] [Specimen.SearchExhaustive α P] :
    Specimen.CheckerSearch α P where
  search size leafSize k :=
    ((EnumFor.enum (P := P) (G := Specimen.Search) size leafSize).run
      (Specimen.Verdict.ofCheck ∘ k)).toCheck

instance {α : Type} {P : α → Prop} [EnumFor α P] : Specimen.CheckerSearch α P where
  search size leafSize k :=
    ((EnumFor.enum (P := P) (G := Specimen.Search) size leafSize).run
      (Specimen.Verdict.ofCheck ∘ k)).toCheckBounded

instance (priority := low) {α : Type} {P : α → Prop} [EnumSizedSuchThat α P] :
    Specimen.CheckerSearch α P where
  search size leafSize k :=
    Specimen.boundedCheck (EnumeratorCombinators.enumeratingOpt (EnumSizedSuchThat.enumSizedST P size) k leafSize)

instance {α : Type} {val : α} : Specimen.SearchExhaustive α (fun x => x = val) := ⟨⟩
instance {α : Type} {val : α} : Specimen.SearchExhaustive α (fun x => val = x) := ⟨⟩

/-- Whether some value of `α` up to the leaf size satisfies the continuation. -/
class Specimen.CheckerSearchAll (α : Type) where
  search : (leafSize : Nat) → (α → Except GenError Bool) → Except GenError Bool

instance [Basalt.ArbitrarySized α] : Specimen.CheckerSearchAll α where
  search leafSize k :=
    ((Basalt.ArbitrarySized.arbitrarySized (G := Specimen.Search) leafSize).run
      (Specimen.Verdict.ofCheck ∘ k)).toCheckBounded

instance (priority := low) [Enum α] : Specimen.CheckerSearchAll α where
  search leafSize k := Specimen.boundedCheck (EnumeratorCombinators.enumerating Enum.enum k leafSize)

/-- An enumerator of a checker's own `derive_mutual` block, which the checker reaches directly
rather than through `CheckerSearch`: the worker at `Search`, with its own budgets. -/
def Specimen.searchWorker (s : Specimen.Search α) (k : α → Except GenError Bool) :
    Except GenError Bool :=
  (s.run (Specimen.Verdict.ofCheck ∘ k)).toCheckBounded

/-- A Basalt-derived enumerator runs as an `EnumSizedSuchThat`, read at `ExceptT Exhaustion Finite`:
everything up to the size, by its law exactly what the enumerator can succeed with. A derived
checker's premise is enumerated this way, at the checker's budget, its leaf size the size a checker
hands an enumerator (`EnumeratorCombinators.enumeratingOpt`). Low priority, as above. -/
instance (priority := low) {α : Type} {P : α → Prop} [EnumFor α P] : EnumSizedSuchThat α P where
  enumSizedST size := fun leafSize =>
    Specimen.toEnumeratorEntries
      (EnumFor.enum (P := P) (G := ExceptT Specimen.Exhaustion Specimen.Finite) size leafSize).run

/-- A Basalt unconstrained generator is one of Specimen's enumerators, read at `Finite`: the values up
to the size, lazily. A derived checker draws an unconstrained value this way. Only for a
`Basalt.SizeBounded` instance, whose reading is defined at every size: an undefined reading would
have to be listed as no values, which a checker reads as none existing. Low priority, as above. -/
instance (priority := low) [Basalt.ArbitrarySized α] [Basalt.SizeBounded α] : Enum α where
  enum size :=
    match Basalt.ArbitrarySized.arbitrarySized (G := Specimen.Finite) size with
    | .mk n index => Specimen.Finite.lazyValues n index 0
    -- Not reached for a `SizeBounded` instance.
    | .undef => .lnil

/-! ## Leaf instances for equality constraints

Derived schedules bottom out in premises `x = e` (or `e = x`) whenever an output is determined by
unification rather than generated. Specimen supplies these for `ArbitrarySizedSuchThat`; the Basalt
path needs the same, or any relation with a determined output fails to resolve a sub-producer. -/

/-- An output determined by a right-hand equality is produced directly. Named, so a proof about a
derived generator that delegated to it can unfold it. -/
instance instBacktrackGenForEqRight {α : Type} {val : α} : BacktrackGenFor α (fun x => x = val) where
  gen _ _ := pure val

/-- As above, for `val = x`. Both orientations occur: the deriver does not normalise the direction of
an equality premise. -/
instance instBacktrackGenForEqLeft {α : Type} {val : α} : BacktrackGenFor α (fun x => val = x) where
  gen _ _ := pure val

instance instEnumForEqRight {α : Type} {val : α} : EnumFor α (fun x => x = val) where
  enum _ _ := pure val

instance instEnumForEqLeft {α : Type} {val : α} : EnumFor α (fun x => val = x) where
  enum _ _ := pure val

/-- A pair constrained to be equal: generate one value and duplicate it. The counterpart of Specimen's
`ArbitrarySizedSuchThat (α × α) (fun (l, r) => l = r)`. -/
instance instBacktrackGenForEqPair {α : Type} [Basalt.ArbitrarySized α] :
    BacktrackGenFor (α × α) (fun (l, r) => l = r) where
  gen _ leafSize := do
    let a ← Basalt.ArbitrarySized.arbitrarySized leafSize
    pure (a, a)

instance instEnumForEqPair {α : Type} [Basalt.ArbitrarySized α] :
    EnumFor (α × α) (fun (l, r) => l = r) where
  enum _ leafSize := do
    let a ← Basalt.ArbitrarySized.arbitrarySized leafSize
    pure (a, a)

/-! ## Leaf instances for bounds on a natural number

A premise `n ≤ x`, `n < x`, `x ≤ n` or `x < n` on a value `x` nothing else fixes: produced directly,
an unbounded one up to the leaf size above its bound, rather than drawn freely and checked. The
counterparts of the generate-and-test Specimen's Plausible path falls back to. -/

instance instBacktrackGenForNatGe {n : Nat} : BacktrackGenFor Nat (fun x => n ≤ x) where
  gen _ leafSize := do
    let k ← chooseNat 0 leafSize
    pure (n + k)

instance instBacktrackGenForNatGt {n : Nat} : BacktrackGenFor Nat (fun x => n < x) where
  gen _ leafSize := do
    let k ← chooseNat 0 leafSize
    pure (n + 1 + k)

instance instBacktrackGenForNatLe {n : Nat} : BacktrackGenFor Nat (fun x => x ≤ n) where
  gen _ _ := chooseNat 0 n

instance instBacktrackGenForNatLt {n : Nat} : BacktrackGenFor Nat (fun x => x < n) where
  gen _ _ := if 0 < n then chooseNat 0 (n - 1) else Specimen.refute

instance instEnumForNatGe {n : Nat} : EnumFor Nat (fun x => n ≤ x) where
  enum _ leafSize := do
    let k ← chooseNat 0 leafSize
    pure (n + k)

instance instEnumForNatGt {n : Nat} : EnumFor Nat (fun x => n < x) where
  enum _ leafSize := do
    let k ← chooseNat 0 leafSize
    pure (n + 1 + k)

instance instEnumForNatLe {n : Nat} : EnumFor Nat (fun x => x ≤ n) where
  enum _ _ := chooseNat 0 n

instance instEnumForNatLt {n : Nat} : EnumFor Nat (fun x => x < n) where
  enum _ _ := if 0 < n then chooseNat 0 (n - 1) else Specimen.refute

/-! A bound or a membership on a pair nothing else fixes: the scheduler asks for both at once. -/

instance instBacktrackGenForNatLtPair :
    BacktrackGenFor (Nat × Nat) (fun (a, b) => a < b) where
  gen _ leafSize := do
    let a ← chooseNat 0 leafSize
    let k ← chooseNat 0 leafSize
    pure (a, a + 1 + k)

instance instEnumForNatLtPair :
    EnumFor (Nat × Nat) (fun (a, b) => a < b) where
  enum _ leafSize := do
    let a ← chooseNat 0 leafSize
    let k ← chooseNat 0 leafSize
    pure (a, a + 1 + k)

instance instBacktrackGenForNatLePair :
    BacktrackGenFor (Nat × Nat) (fun (a, b) => a ≤ b) where
  gen _ leafSize := do
    let a ← chooseNat 0 leafSize
    let k ← chooseNat 0 leafSize
    pure (a, a + k)

instance instEnumForNatLePair :
    EnumFor (Nat × Nat) (fun (a, b) => a ≤ b) where
  enum _ leafSize := do
    let a ← chooseNat 0 leafSize
    let k ← chooseNat 0 leafSize
    pure (a, a + k)

instance instBacktrackGenForMemPair {α : Type} [Basalt.ArbitrarySized α] :
    BacktrackGenFor (List α × α) (fun (l, x) => x ∈ l) where
  gen _ leafSize := do
    let x ← Basalt.ArbitrarySized.arbitrarySized leafSize
    let l : List α ← Basalt.ArbitrarySized.arbitrarySized leafSize
    let i ← chooseNat 0 l.length (Nat.zero_le _)
    pure (l.take i ++ x :: l.drop i, x)

instance instEnumForMemPair {α : Type} [Basalt.ArbitrarySized α] :
    EnumFor (List α × α) (fun (l, x) => x ∈ l) where
  enum _ leafSize := do
    let x ← Basalt.ArbitrarySized.arbitrarySized leafSize
    let l : List α ← Basalt.ArbitrarySized.arbitrarySized leafSize
    let i ← chooseNat 0 l.length (Nat.zero_le _)
    pure (l.take i ++ x :: l.drop i, x)

/-- An element of a known list, each position alike. -/
instance instBacktrackGenForMem {α : Type} {l : List α} : BacktrackGenFor α (fun x => x ∈ l) where
  gen _ _ := if 0 < l.length then do
      let i ← chooseNat 0 (l.length - 1) (Nat.zero_le _)
      match l[i]? with
      | some x => pure x
      | none => Specimen.refute
    else Specimen.refute

instance instEnumForMem {α : Type} {l : List α} : EnumFor α (fun x => x ∈ l) where
  enum _ _ := if 0 < l.length then do
      let i ← chooseNat 0 (l.length - 1) (Nat.zero_le _)
      match l[i]? with
      | some x => pure x
      | none => Specimen.refute
    else Specimen.refute

