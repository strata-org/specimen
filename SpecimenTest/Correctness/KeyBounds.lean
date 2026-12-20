import Specimen.DeriveKeyBounds
import Specimen.SizeFloors
import Specimen.Correctness.BalBSTFloorTest
import Specimen.Enum.WeightedBacktrackWith

/-! Key narrowing outside the shape the first emitter handled: several outputs, key arguments not in
fixed positions, a single child, and `Int` keys. Each tight worker is compared with the same
derivation without narrowing, by its exact success probability. -/

namespace KeyBoundsTest
open BalBSTTest Specimen Basalt

abbrev Exact := ExceptT Exhaustion WFinite

def successOf {α : Type} (run : Exact α) : Rat :=
  match WFinite.entries? run.run with
  | none => 0
  | some es => es.foldl (fun total (out, p) => match out with
      | .ok _ => total + p
      | .error _ => total) 0

derive_key_range betweenRange from Between

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true

/-! ## Red-black trees: five arguments, two outputs (the root's colour and the tree) -/

namespace RedBlack

inductive Color where
  | red | black
  deriving Repr, DecidableEq

inductive RBTree where
  | leaf
  | node (c : Color) (l : RBTree) (k : Nat) (r : RBTree)
  deriving Repr

inductive RB : Nat → Nat → Color → Nat → RBTree → Prop where
  | leaf : ∀ lo hi, RB lo hi .black 0 .leaf
  | red : ∀ lo hi n k l r, Between lo hi k →
      RB lo k .black n l → RB (k + 1) hi .black n r → RB lo hi .red n (.node .red l k r)
  | black : ∀ lo hi n k cl cr l r, Between lo hi k →
      RB lo k cl n l → RB (k + 1) hi cr n r → RB lo hi .black (n + 1) (.node .black l k r)

namespace Seed
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Seed

abbrev rbFloor :=
  Seed.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Seed.floor

-- The floor reads the black height, argument 3; the keys are arguments 0 and 1.
derive_key_capacity capacity for RB keys 0 1 using
  Seed.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Seed.floor

namespace Loose
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Loose

namespace Tight
set_option specimen.emitSound true in
set_option specimen.intervalFloors true in
set_option trace.specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Tight

abbrev Worker := Nat → Nat → Nat → Nat → Nat → Nat → Exact (Color × RBTree)
abbrev loose : Worker :=
  Loose.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Loose
abbrev tight : Worker :=
  Tight.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Tight

def success (w : Worker) (lo hi n budget : Nat) : Rat := successOf (w (budget + 1) budget budget lo hi n)

#eval (success loose 0 7 2 4, success tight 0 7 2 4)
#guard success loose 0 7 2 4 < success tight 0 7 2 4
#print axioms capacity.sound
#print axioms Tight.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Tight.sound

/-! A red node's children have its own black height and go to the other spec of `RB` in the block
(root colour given), so a structural floor counts them as nothing and is `1` from height 1 on. The
block's floors are a least fixpoint instead (`DeriveFloors.fixFloorCmds`), every call counting:
they are the true minimum, `2ⁿ - 1`, and the capacity above is proved for both specs together.
So the tightest inputs, exactly the keys and the size the black height needs, are certain. -/

#guard (List.range 5).map rbFloor == [0, 1, 3, 7, 15]
#guard success tight 0 7 3 7 == 1
#print axioms capacity.fixSound

/-! A floor given by hand still works, proved as a capacity and registered as the size floor of
both specs; here it agrees with the derived one. -/

def rbNeed : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * rbNeed n + 1

#guard (List.range 5).map rbNeed == (List.range 5).map rbFloor

namespace Hand
derive_key_capacity capacity for RB keys 0 1 using rbNeed reading [3]
local size_floor RB using rbNeed reading [3]
set_option specimen.emitSound true in
set_option specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Hand

abbrev hand : Worker :=
  Hand.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Hand

#guard success hand 0 7 3 7 == 1
#print axioms Hand.capacity.sound
#print axioms Hand.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Hand.sound

/-! The generator never reads `W.floor`'s fixed iteration (`specimen.floorFuel`). A split of size
`n` reads iteration `n + 1`, and a key cut reads one past every key count it compares; each call
costs one, so those iterations decide exactly what the least fixpoint decides. With the fuel at `1`,
`W.floor` is wrong from height 2 on, and generation is still exact. -/

namespace Shallow
namespace Seed
set_option specimen.floorFuel 1 in
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Seed

abbrev shallowFloor :=
  Seed.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Shallow_Seed.floor

#guard (List.range 5).map shallowFloor == [0, 1, 1, 1, 1]

derive_key_capacity capacity for RB keys 0 1 using
  Seed.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Shallow_Seed.floor

set_option specimen.floorFuel 1 in
set_option specimen.emitSound true in
set_option specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Shallow

abbrev shallow : Worker :=
  Shallow.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Shallow

/-! The control: a size floor that is `W.floor` under another name, so the split reads its fixed
iteration, as generation did before reading the iteration past the size. -/
namespace Capped
local size_floor RB using Shallow.shallowFloor reading [3]
set_option specimen.floorFuel 1 in
set_option specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi n => ∃ c t, RB lo hi c n t)
end Capped

abbrev capped : Worker :=
  Capped.specimen_gen_KeyBoundsTest_RedBlack_RB_2_4__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_RedBlack_Capped

#eval success capped 0 7 3 7
#guard success capped 0 7 3 7 < 1
#guard success shallow 0 7 3 7 == 1
#guard success shallow 0 15 4 15 == 1

end RedBlack

/-! ## A range whose key is its first argument, and a single child above the key -/

namespace Chain

/-- `k` lies in `[lo, hi)`, with the key first. -/
inductive Within : Nat → Nat → Nat → Prop where
  | mk : ∀ k lo hi, lo ≤ k → k < hi → Within k lo hi

instance (lo hi : Nat) : BacktrackGenFor Nat (fun k => Within k lo hi) where
  gen _ _ := if h : lo < hi then chooseNat lo (hi - 1) (by omega) else Specimen.Fail.fail

open Specimen.Correctness in
@[specimen_sound] theorem within_gen (lo hi s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun k => Within k lo hi) (G := SGen) s l)
      (fun k => Within k lo hi) := by
  show succObs.spec (if h : lo < hi then chooseNat lo (hi - 1) (by omega) else Specimen.Fail.fail : SGen Nat) _
  split
  · walk
    exact Within.mk _ _ _ (by omega) (by omega)
  · walk

derive_key_range withinRange from Within

/-- `Chain lo hi n xs`: `n` strictly increasing keys in `[lo, hi)`. -/
inductive Chain : Nat → Nat → Nat → List Nat → Prop where
  | nil : ∀ lo hi, Chain lo hi 0 []
  | cons : ∀ lo hi n k xs, Within k lo hi → Chain (k + 1) hi n xs → Chain lo hi (n + 1) (k :: xs)

namespace Seed
scoped derive_mutual generator (fun lo hi n => ∃ xs, Chain lo hi n xs)
end Seed

derive_key_capacity capacity for Chain keys 0 1 using
  Seed.specimen_gen_KeyBoundsTest_Chain_Chain_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_Chain_Seed.floor

namespace Loose
scoped derive_mutual generator (fun lo hi n => ∃ xs, Chain lo hi n xs)
end Loose

namespace Tight
set_option specimen.emitSound true in
set_option specimen.intervalFloors true in
set_option trace.specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi n => ∃ xs, Chain lo hi n xs)
end Tight

abbrev Worker := Nat → Nat → Nat → Nat → Nat → Nat → Exact (List Nat)
abbrev loose : Worker :=
  Loose.specimen_gen_KeyBoundsTest_Chain_Chain_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_Chain_Loose
abbrev tight : Worker :=
  Tight.specimen_gen_KeyBoundsTest_Chain_Chain_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_Chain_Tight

def success (w : Worker) (lo hi n budget : Nat) : Rat := successOf (w (budget + 1) budget budget lo hi n)

-- Four increasing keys from [0, 6): narrowing leaves room for the rest at every step, so the tight
-- worker never fails, while the loose one often draws a key too high.
#eval (success loose 0 6 4 5, success tight 0 6 4 5)
#guard success tight 0 6 4 5 == 1
#guard success loose 0 6 4 5 < 1
#print axioms Tight.specimen_gen_KeyBoundsTest_Chain_Chain_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_Chain_Tight.sound

end Chain

/-! ## Integer keys -/

namespace IntKeys

inductive IntBetween : Int → Int → Int → Prop where
  | mk : ∀ lo hi k, lo ≤ k → k < hi → IntBetween lo hi k

instance (lo hi : Int) : BacktrackGenFor Int (fun k => IntBetween lo hi k) where
  gen _ _ := if h : lo < hi then (do
      let i ← chooseNat 0 ((hi - lo).toNat - 1) (Nat.zero_le _)
      pure (lo + i)) else Specimen.Fail.fail

open Specimen.Correctness in
@[specimen_sound] theorem intBetween_gen (lo hi : Int) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun k => IntBetween lo hi k) (G := SGen) s l)
      (fun k => IntBetween lo hi k) := by
  show succObs.spec (if h : lo < hi then (do
      let i ← chooseNat 0 ((hi - lo).toNat - 1) (Nat.zero_le _)
      pure (lo + i)) else Specimen.Fail.fail : SGen Int) _
  split
  · walk
    exact IntBetween.mk _ _ _ (by omega) (by omega)
  · walk

derive_key_range intRange from IntBetween

inductive Shape where
  | leaf
  | pair (left right : Shape)
  deriving Repr

inductive ITree where
  | leaf
  | node (l : ITree) (k : Int) (r : ITree)
  deriving Repr

inductive Shaped : Int → Int → Shape → ITree → Prop where
  | leaf : ∀ lo hi, Shaped lo hi .leaf .leaf
  | node : ∀ lo hi a b k l r, IntBetween lo hi k →
      Shaped lo k a l → Shaped (k + 1) hi b r → Shaped lo hi (.pair a b) (.node l k r)

namespace Seed
scoped derive_mutual generator (fun lo hi shape => ∃ t, Shaped lo hi shape t)
end Seed

derive_key_capacity capacity for Shaped keys 0 1 using
  Seed.specimen_gen_KeyBoundsTest_IntKeys_Shaped_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_IntKeys_Seed.floor

namespace Loose
scoped derive_mutual generator (fun lo hi shape => ∃ t, Shaped lo hi shape t)
end Loose

namespace Tight
set_option specimen.emitSound true in
set_option specimen.intervalFloors true in
set_option trace.specimen.intervalFloors true in
scoped derive_mutual generator (fun lo hi shape => ∃ t, Shaped lo hi shape t)
end Tight

abbrev Worker := Nat → Nat → Nat → Int → Int → Shape → Exact ITree
abbrev loose : Worker :=
  Loose.specimen_gen_KeyBoundsTest_IntKeys_Shaped_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_IntKeys_Loose
abbrev tight : Worker :=
  Tight.specimen_gen_KeyBoundsTest_IntKeys_Shaped_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_IntKeys_Tight

def success (w : Worker) (lo hi : Int) (s : Shape) (budget : Nat) : Rat :=
  successOf (w (budget + 1) budget budget lo hi s)

-- Three nodes over negative keys [-3, 1): only the middle keys can be the root.
def three : Shape := .pair (.pair .leaf .leaf) .leaf
#eval (success loose (-3) 1 three 3, success tight (-3) 1 three 3)
#guard success loose (-3) 1 three 3 < success tight (-3) 1 three 3
#guard success tight (-3) 0 three 3 == 1
#print axioms capacity.sound
#print axioms Tight.specimen_gen_KeyBoundsTest_IntKeys_Shaped_3__SpecimenTest_Correctness_KeyBounds_KeyBoundsTest_IntKeys_Tight.sound

end IntKeys

end KeyBoundsTest
