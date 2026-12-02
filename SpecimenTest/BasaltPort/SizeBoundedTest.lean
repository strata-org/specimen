import Specimen
import Specimen.Basalt

/-! `Basalt.SizeBounded` gates `Specimen.BasaltBridge`'s `Enum` instance: an enumeration reads an
`ArbitrarySized` instance only when it has finitely many values at each size. -/

namespace SizeBoundedTest

inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree
  deriving Basalt.ArbitrarySized

/-- A derived instance whose fields are all bounded is marked, so it enumerates through the bridge. -/
example : Basalt.SizeBounded Tree := inferInstance
example : Enum Tree := inferInstance

/-- Only an unsized generator: geometric, so infinitely many values at every size. -/
structure Big where
  n : Nat

instance : Basalt.Arbitrary Big := ⟨Big.mk <$> Basalt.Nat.arbitraryGen⟩

-- The size-ignoring instance makes `Big` an `ArbitrarySized`, but not `SizeBounded`, so there is no
-- `Enum Big`, rather than one that lists no values.
/--
error: failed to synthesize
  Enum Big

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Enum Big

-- The bridge is lazy: the first of 10⁸ values comes without building the rest.
#guard match (Enum.enum (α := Nat) 100000000 : LazyList Nat) with
  | .lcons x _ => x == 0
  | .lnil => false

end SizeBoundedTest
