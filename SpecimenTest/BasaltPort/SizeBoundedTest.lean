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

/-- A type only the bridge enumerates (Specimen has no `Enum` of its own for it). -/
structure W where
  n : Nat
  deriving Basalt.ArbitrarySized

instance : Basalt.SizeBounded W := ⟨⟩

-- The bridge lists the values below the size. (Not lazily in the size: the first value costs time
-- linear in it, as reading the `Nat` generator at `Finite` does.)
#guard (Enum.enum (α := W) 3 : LazyList W).toList.map (·.n) == [0, 1, 2]

end SizeBoundedTest
