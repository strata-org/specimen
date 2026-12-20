import Specimen
import Specimen.Visual
import Plausible.DeriveArbitrary

/-! # Tilings

`Tiles w h p`: the picture `p` exactly covers a `w × h` grid of unit cells. A picture is a solid
colour, or two pictures side by side or one above the other, each split recording the size of
its first part. `Split n a b` says `a + b = n` with both parts at least 1, so every tile has
positive size. Specimen derives the generator, including the choice of where to cut.

The derived generator splits its size budget between the two halves of a cut, so a larger size
buys more tiles: about 4 at size 10 and about 10 at size 40 on an `8 × 6` grid.
-/

namespace Specimen.Visual.Mondrian

open Specimen.Visual Svg ProofWidgets Lean Plausible Schedules

inductive Paint where
  | red | blue | yellow | white | black
  deriving BEq, DecidableEq, Repr, Arbitrary

inductive Pic where
  | solid : Paint → Pic
  | beside : Nat → Pic → Pic → Pic
  | above : Nat → Pic → Pic → Pic
  deriving BEq, Repr

inductive Split : Nat → Nat → Nat → Prop where
  | one : Split (n + 2) 1 (n + 1)
  | more : Split n a b → Split (n + 1) (a + 1) b

inductive Tiles : Nat → Nat → Pic → Prop where
  | solid : Tiles (w + 1) (h + 1) (.solid c)
  | beside : Split w a b → Tiles a h l → Tiles b h r → Tiles w h (.beside a l r)
  | above : Split h a b → Tiles w a t → Tiles w b u → Tiles w h (.above a t u)

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

/-- Constructor weights for `Tiles`: cut three times as often as stopping, while size lasts. The
default weights stop at a solid tile often enough that a third of all pictures are one colour. -/
def cutHeavy (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (_scoreBadness : Nat) (isRec : Bool) (size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if isRec then (if size == 0 then 0 else 3) else 1

set_option specimen.weightFn "Specimen.Visual.Mondrian.cutHeavy" in
derive_mutual
  (fun w h => ∃ (p : Pic), Tiles w h p)

/-! ## Drawing -/

def paint : Paint → String
  | .red => "#d7261e"
  | .blue => "#1f4fa3"
  | .yellow => "#f4c51d"
  | .white => "#f3f1ea"
  | .black => "#16161a"

/-- Rectangles of a picture placed in `(x, y, w, h)` grid units. -/
def cells : Pic → Nat → Nat → Nat → Nat → List (Nat × Nat × Nat × Nat × Paint)
  | .solid c, x, y, w, h => [(x, y, w, h, c)]
  | .beside a l r, x, y, w, h => cells l x y a h ++ cells r (x + a) y (w - a) h
  | .above a t u, x, y, w, h => cells t x y w a ++ cells u x (y + a) w (h - a)

def drawPic (w h : Nat) (p : Pic) : Html :=
  let u : Float := 18
  let gap : Float := 3
  let rs := (cells p 0 0 w h).map fun (x, y, cw, ch, c) =>
    rect (x.toFloat * u + gap / 2) (y.toFloat * u + gap / 2) (cw.toFloat * u - gap) (ch.toFloat * u - gap) (paint c)
  let n := (cells p 0 0 w h).length
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg (w.toFloat * u) (h.toFloat * u) ((rect 0 0 (w.toFloat * u) (h.toFloat * u) "#16161a") :: rs).toArray,
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text s!"{n} tile{if n == 1 then "" else "s"}"] ]

#draw_samples (fun p => Tiles 8 6 p) 12 40 using drawPic 8 6

#draw_samples (fun p => Tiles 12 4 p) 6 40 using drawPic 12 4

end Specimen.Visual.Mondrian
