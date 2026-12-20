import Specimen
import Specimen.Visual

/-! # Braids

`Braid k cur goal word`: `word` is exactly `k` crossings of four strands that rearrange the
strands from order `cur` into order `goal`. Crossing `i` swaps the strands at positions `i` and
`i + 1`; `over i` takes the left strand over the right one, `under i` takes it beneath.

Each of the six crossings is its own constructor, so the derived generator searches: when a
partial word can no longer reach `goal` in the steps left, it backtracks into other crossings.
With `goal` equal to the starting order the samples are pure braids, where every strand ends
where it began. -/

namespace Specimen.Visual.Braids

open Specimen.Visual Svg ProofWidgets Lean

inductive Cross where
  | over : Nat → Cross
  | under : Nat → Cross
  deriving BEq, Repr

def swapAt (i : Nat) (xs : List Nat) : List Nat :=
  match xs[i]?, xs[i + 1]? with
  | some a, some b => (xs.set i b).set (i + 1) a
  | _, _ => xs

inductive Braid : Nat → List Nat → List Nat → List Cross → Prop where
  | done : Braid 0 p p []
  | over0 : Braid k (swapAt 0 cur) goal w → Braid (k + 1) cur goal (.over 0 :: w)
  | under0 : Braid k (swapAt 0 cur) goal w → Braid (k + 1) cur goal (.under 0 :: w)
  | over1 : Braid k (swapAt 1 cur) goal w → Braid (k + 1) cur goal (.over 1 :: w)
  | under1 : Braid k (swapAt 1 cur) goal w → Braid (k + 1) cur goal (.under 1 :: w)
  | over2 : Braid k (swapAt 2 cur) goal w → Braid (k + 1) cur goal (.over 2 :: w)
  | under2 : Braid k (swapAt 2 cur) goal w → Braid (k + 1) cur goal (.under 2 :: w)

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

derive_mutual
  (fun k cur goal => ∃ (w : List Cross), Braid k cur goal w)

/-! ## Drawing -/

def strandColor (s : Nat) : String :=
  #["hsl(355, 70%, 58%)", "hsl(205, 70%, 52%)", "hsl(45, 90%, 50%)", "hsl(150, 50%, 42%)"][s % 4]!

def drawBraid (start : List Nat) (word : List Cross) : Html := Id.run do
  let gapX : Float := 26
  let rowH : Float := 24
  let pad : Float := 12
  let n := start.length
  let x := fun (p : Nat) => pad + gapX * p.toFloat
  let mut cur := start
  let mut out : List Html := []
  let mut r := 0
  for c in word do
    let (i, leftOver) := match c with | .over i => (i, true) | .under i => (i, false)
    let y0 := pad + rowH * r.toFloat; let y1 := y0 + rowH
    for p in List.range n do
      if p != i && p != i + 1 then
        out := out ++ [line (x p) y0 (x p) y1 (strandColor (cur[p]?.getD 0)) 4]
    let a := cur[i]?.getD 0; let b := cur[i + 1]?.getD 0
    -- a runs left to right, b right to left; draw the lower one in two halves around the gap.
    let (topS, topFrom, topTo, lowS, lowFrom, lowTo) :=
      if leftOver then (a, x i, x (i + 1), b, x (i + 1), x i) else (b, x (i + 1), x i, a, x i, x (i + 1))
    let mx := (lowFrom + lowTo) / 2; let my := (y0 + y1) / 2
    let f := 0.3
    out := out ++ [
      line lowFrom y0 (lowFrom + (mx - lowFrom) * (1 - f)) (y0 + (my - y0) * (1 - f)) (strandColor lowS) 4,
      line (lowTo + (mx - lowTo) * (1 - f)) (y1 + (my - y1) * (1 - f)) lowTo y1 (strandColor lowS) 4,
      line topFrom y0 topTo y1 (strandColor topS) 4 ]
    cur := swapAt i cur
    r := r + 1
  let ends := (List.range n).flatMap fun p =>
    [circle (x p) pad 3.5 (strandColor (start[p]?.getD 0)),
     circle (x p) (pad + rowH * r.toFloat) 3.5 (strandColor (cur[p]?.getD 0))]
  return svg (2 * pad + gapX * (n - 1).toFloat) (2 * pad + rowH * r.toFloat) (out ++ ends).toArray

-- Pure braids: eight crossings that bring every strand back to its starting place.
#draw_samples (fun w => Braid 8 [0, 1, 2, 3] [0, 1, 2, 3] w) 12 12 using drawBraid [0, 1, 2, 3]

-- Seven crossings that rotate the strands one place to the left.
#draw_samples (fun w => Braid 7 [0, 1, 2, 3] [1, 2, 3, 0] w) 12 12 using drawBraid [0, 1, 2, 3]

end Specimen.Visual.Braids
