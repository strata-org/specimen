import Specimen
import Specimen.Basalt
import Specimen.Visual
import Specimen.DeriveKeyBounds

/-! # Red-black trees

`RB lo hi c n t`: `t` is a binary search tree over keys in `[lo, hi)` whose root has colour `c`
and whose black height is `n`. Red nodes have black children, and both children of a node have
the same black height, so the two red-black rules are part of the relation's constructors.

The same relation is derived twice:

* `Loose`: each key is drawn uniformly from the node's whole interval. A key near an edge can leave
  one side too few keys for the black height it needs, and that run fails: about half the runs
  at black height 3 on `[0,24)`, and 99 in 100 at black height 4.
* `Tight`: with `specimen.intervalFloors`. The derived floors, the fewest keys and nodes a tree of
  each black height has, narrow every key draw before it happens (as a proved key capacity) and
  guarantee every call the size it needs when a rule's size is split. No run fails, even with
  exactly the 15 keys and the size 15 black height 4 needs.

The tight generator is emitted for Basalt; `Specimen.Basalt` runs it as a Plausible generator, which
is what `#draw_samples` samples. -/

namespace Specimen.Visual.RedBlack

open Specimen.Visual Svg ProofWidgets Lean Basalt

inductive Color where
  | red | black
  deriving BEq, DecidableEq, Repr

inductive RBT where
  | leaf : RBT
  | node : Color → RBT → Nat → RBT → RBT
  deriving BEq, Repr

/-- A key in `[lo, hi)`. -/
inductive Between : Nat → Nat → Nat → Prop where
  | mk : lo ≤ k → k < hi → Between lo hi k

/-- Uniform over `[lo, hi)`. -/
instance (lo hi : Nat) : BacktrackGenFor Nat (fun k => Between lo hi k) where
  gen _ _ := if h : lo < hi then chooseNat lo (hi - 1) (by omega) else Specimen.Fail.fail

derive_key_range betweenRange from Between

inductive RB : Nat → Nat → Color → Nat → RBT → Prop where
  | leaf : RB lo hi .black 0 .leaf
  | red : Between lo hi k → RB lo k .black n l → RB (k + 1) hi .black n r →
      RB lo hi .red n (.node .red l k r)
  | black : Between lo hi k → RB lo k cl n l → RB (k + 1) hi cr n r →
      RB lo hi .black (n + 1) (.node .black l k r)

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace Loose
scoped derive_mutual (fun lo hi n => ∃ (c : Color) (t : RBT), RB lo hi c n t)
end Loose

section
set_option specimen.emitBasalt true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true

-- A first derivation for its floors: the fewest nodes, and so keys, a red-black tree of each black
-- height has. A red node's children go to the block's other spec (root colour given) at the same
-- black height, so the floors are the block's least fixpoint (`DeriveFloors.fixFloorCmds`):
-- `2ⁿ - 1`. `derive_key_capacity` proves them a key capacity of `RB`.
namespace Seed
scoped derive_mutual (fun lo hi n => ∃ (c : Color) (t : RBT), RB lo hi c n t)
end Seed

derive_key_capacity rbCapacity for RB keys 0 1 using
  Seed.specimen_gen_Specimen_Visual_RedBlack_RB_2_4__Specimen_Visual_RedBlack_Specimen_Visual_RedBlack_Seed.floor

-- Narrowed key draws; its own derived floors share the size.
namespace Tight
set_option specimen.intervalFloors true in
scoped derive_mutual (fun lo hi n => ∃ (c : Color) (t : RBT), RB lo hi c n t)
end Tight
end

/-! ## Drawing -/

partial def RBT.depth : RBT → Nat
  | .leaf => 0
  | .node _ l _ r => 1 + max l.depth r.depth

partial def RBT.size : RBT → Nat
  | .leaf => 0
  | .node _ l _ r => l.size + 1 + r.size

/-- Independent check of both colour rules and the search order, so a bad sample shows. -/
partial def RBT.ok (lo hi : Nat) : RBT → Option Nat
  | .leaf => some 0
  | .node c l k r => do
    guard (lo ≤ k ∧ k < hi)
    if c == .red then
      for child in [l, r] do
        if let .node .red .. := child then none
    let bl ← l.ok lo k
    let br ← r.ok (k + 1) hi
    guard (bl == br)
    return bl + (if c == .black then 1 else 0)

def drawRB (lo hi : Nat) (ct : Color × RBT) : Html :=
  let t := ct.2
  let n := hi - lo
  let u : Float := 14
  let rowH : Float := 30
  let w := u * n.toFloat + 10
  let h := rowH * t.depth.toFloat + 10
  let px := fun (k : Nat) => 5 + u * ((k - lo).toFloat + 0.5)
  let py := fun (d : Nat) => 16 + rowH * d.toFloat
  let rec go (t : RBT) (d : Nat) (parent : Option (Float × Float)) : List Html :=
    match t with
    | .leaf => []
    | .node c l k r =>
      let x := px k; let y := py d
      let edge := match parent with
        | some (x0, y0) => [line x0 y0 x y faint 1.5]
        | none => []
      let fill := if c == .red then "hsl(355, 75%, 55%)" else "#1b1b1f"
      edge ++ go l (d + 1) (some (x, y)) ++ go r (d + 1) (some (x, y)) ++
        [circle x y 7 fill fg 1, text x (y + 3) (toString k) "#fff" 7.5 (weight := "bold")]
  let verdict := match t.ok lo hi with
    | some bh => s!"{t.size} keys, black height {bh}"
    | none => "breaks a red-black rule"
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg w h (go t 0 none).toArray,
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text verdict] ]

-- Black height 3 on [0, 24): the loose generator fails about half its runs.
open Loose in
#draw_samples (fun (ct : Color × RBT) => RB 0 24 ct.1 3 ct.2) 12 30 using drawRB 0 24

-- The same relation with narrowed key draws and the size floor: every run succeeds.
open Tight in
#draw_samples (fun (ct : Color × RBT) => RB 0 24 ct.1 3 ct.2) 12 40 using drawRB 0 24

-- Black height 4 with exactly the 15 keys and the size 15 it needs: still every run succeeds.
open Tight in
#draw_samples (fun (ct : Color × RBT) => RB 0 15 ct.1 4 ct.2) 8 15 using drawRB 0 15

end Specimen.Visual.RedBlack
