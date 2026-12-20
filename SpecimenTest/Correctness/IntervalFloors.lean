import Specimen.DeriveKeyBounds
import Specimen.Correctness.BalBSTFloorTest
import Specimen.Enum.WeightedBacktrackWith

namespace IntervalFloorTest
open BalBSTTest Specimen

-- A child that needs no keys says nothing about the pivot; one that needs keys bounds it.
#guard Cut.below (10 : Nat) 0 0 == .none
#guard Cut.below (10 : Nat) 2 0 == .lower 12
#guard Cut.above (20 : Nat) 1 1 == .upper 19
-- Intersection of the range with the cuts.
#guard bounds 10 20 [.lower 12, .upper 19, .none] == (12, 19)

derive_key_range betweenRange from Between
derive_key_capacity avlCapacity for AVL keys 0 1 using
  Derived.specimen_gen_BalBSTTest_AVL_3__Specimen_Correctness_BalBSTFloorTest_BalBSTTest_Derived.floor

-- The arithmetic floor does not capture parity. No sufficiency claim is possible or required.
inductive EvenAVL : Nat → Nat → Nat → Tree → Prop where
  | leaf : ∀ lo hi, EvenAVL lo hi 0 .leaf
  | even : ∀ lo hi h k l r, Between lo hi k → k % 2 = 0 →
      EvenAVL lo k h l → EvenAVL (k + 1) hi h r → EvenAVL lo hi (h + 1) (.node l k r)
  | leftHi : ∀ lo hi h k l r, Between lo hi k → k % 2 = 0 →
      EvenAVL lo k (h + 1) l → EvenAVL (k + 1) hi h r → EvenAVL lo hi (h + 2) (.node l k r)
  | rightHi : ∀ lo hi h k l r, Between lo hi k → k % 2 = 0 →
      EvenAVL lo k h l → EvenAVL (k + 1) hi (h + 1) r → EvenAVL lo hi (h + 2) (.node l k r)

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true

namespace Seed
scoped derive_mutual generator (fun lo hi h => ∃ t, EvenAVL lo hi h t)
end Seed

abbrev evenFloor :=
  Seed.specimen_gen_IntervalFloorTest_EvenAVL_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Seed.floor

derive_key_capacity evenCapacity for EvenAVL keys 0 1 using
  Seed.specimen_gen_IntervalFloorTest_EvenAVL_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Seed.floor

namespace Loose
scoped derive_mutual generator (fun lo hi h => ∃ t, EvenAVL lo hi h t)
end Loose

namespace Tight
set_option specimen.emitSound true in
set_option specimen.intervalFloors true in
set_option trace.specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi h => ∃ t, EvenAVL lo hi h t)
end Tight

-- The cuts the tightened worker draws with never exclude a pivot that has valid children.
example {lo hi k hL hR : Nat} {l r : Tree} (hb : Between lo hi k)
    (hl : EvenAVL lo k hL l) (hr : EvenAVL (k + 1) hi hR r) :
    let cs := [Cut.below lo (evenFloor hL) 0, Cut.above hi (evenFloor hR) 1]
    (bounds lo hi cs).1 ≤ k ∧ k < (bounds lo hi cs).2 := by
  intro cs
  exact drawKey_preserves (Between lo hi) cs k hb (by
    intro c hc
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Cut.below_holds (by simp) (evenCapacity.sound _ _ _ _ hl)
    · exact Cut.above_holds (by simp) (evenCapacity.sound _ _ _ _ hr))

-- Height 1 still allows odd pivots in the necessary interval. The parity check is retained.
#guard Cut.below (1 : Nat) (evenFloor 0) 0 == .none
#guard Cut.above (2 : Nat) (evenFloor 0) 1 == .none

abbrev Exact := ExceptT Exhaustion WFinite
abbrev Worker := Nat → Nat → Nat → Nat → Nat → Nat → Exact Tree

def success (worker : Worker) (lo hi h budget : Nat) : Rat :=
  match WFinite.entries? (worker (budget + 1) budget budget lo hi h).run with
  | none => 0
  | some es => es.foldl (fun total (out, p) => match out with
      | .ok _ => total + p
      | .error _ => total) 0

abbrev loose : Worker := Loose.specimen_gen_IntervalFloorTest_EvenAVL_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Loose
abbrev tight : Worker := Tight.specimen_gen_IntervalFloorTest_EvenAVL_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Tight

#eval success loose 0 6 2 2
#eval success tight 0 6 2 2
#guard success loose 0 6 2 2 < success tight 0 6 2 2
#guard success tight 1 2 1 1 == 0 -- the ignored parity restriction still rejects the sole odd key.

#print axioms avlCapacity.sound
#print axioms evenCapacity.sound
#print axioms Tight.specimen_gen_IntervalFloorTest_EvenAVL_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Tight.sound

-- The same mechanism accepts a shape, rather than a numerical height, as its input.
-- Each pair needs one key plus the keys required by its two child shapes.
namespace Shapes
inductive Shape where
  | leaf
  | pair (left right : Shape)

inductive Shaped : Nat → Nat → Shape → Tree → Prop where
  | leaf : ∀ lo hi, Shaped lo hi .leaf .leaf
  | node : ∀ lo hi a b k l r, Between lo hi k →
      Shaped lo k a l → Shaped (k + 1) hi b r →
      Shaped lo hi (.pair a b) (.node l k r)

namespace Seed
scoped derive_mutual generator (fun lo hi shape => ∃ t, Shaped lo hi shape t)
end Seed

abbrev shapeFloor :=
  Seed.specimen_gen_IntervalFloorTest_Shapes_Shaped_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Shapes_Seed.floor

derive_key_capacity capacity for Shaped keys 0 1 using
  Seed.specimen_gen_IntervalFloorTest_Shapes_Shaped_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Shapes_Seed.floor

-- A left child with two internal nodes reserves two keys below the parent pivot.
#guard Cut.below (10 : Nat) (shapeFloor (.pair (.pair .leaf .leaf) .leaf)) 0 == .lower 12
#guard Cut.above (20 : Nat) (shapeFloor (.pair .leaf .leaf)) 1 == .upper 19

namespace Tight
set_option specimen.intervalFloors true in
set_option specimen.emitSound true in
set_option trace.specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi shape => ∃ t, Shaped lo hi shape t)
end Tight

#print axioms capacity.sound
#print axioms Tight.specimen_gen_IntervalFloorTest_Shapes_Shaped_3__SpecimenTest_Correctness_IntervalFloors_IntervalFloorTest_Shapes_Tight.sound
end Shapes

end IntervalFloorTest
