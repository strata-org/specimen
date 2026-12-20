import Specimen
import Specimen.Visual

/-! # Plants

`Grows h f p`: the plant `p` fits under a ceiling of `h` stem segments and branches at most `f`
times along any path from the root. A plant is a stem segment carrying more plant, a fork into
two plants, a leaf or a flower. Drawn with turtle graphics: stems grow up, forks spread left and
right and get shorter, and the pot sets the ceiling. `Potted` adds a two-segment trunk. -/

namespace Specimen.Visual.Plants

open Specimen.Visual Svg ProofWidgets Lean

inductive Plant where
  | leaf : Plant
  | flower : Plant
  | stem : Plant → Plant
  | fork : Plant → Plant → Plant
  deriving BEq, Repr

inductive Grows : Nat → Nat → Plant → Prop where
  | leaf : Grows h f .leaf
  | flower : Grows (h + 1) f .flower
  | stem : Grows h f p → Grows (h + 1) f (.stem p)
  | fork : Grows h f l → Grows h f r → Grows (h + 1) (f + 1) (.fork l r)

/-- Every potted plant starts with two trunk segments. -/
inductive Potted : Nat → Nat → Plant → Prop where
  | mk : Grows h f p → Potted (h + 2) f (.stem (.stem p))

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

/-- Constructor weights: keep growing while there is size left. With the default weights most
samples stop at a bare leaf. -/
def growHeavy (ctorName : Name) (_outputIndices : List Nat) (_deriveSort : Schedules.DeriveSort)
    (_scoreBadness : Nat) (_isRec : Bool) (size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if size == 0 then 1 else
  match ctorName.getString! with
  | "stem" => 6
  | "fork" => 3
  | _ => 1

set_option specimen.weightFn "Specimen.Visual.Plants.growHeavy" in
derive_mutual
  (fun h f => ∃ (p : Plant), Potted h f p)

/-! ## Drawing -/

inductive Mark where
  | seg (x1 y1 x2 y2 w : Float)
  | leaf (x y angle s : Float)
  | bloom (x y s : Float)

/-- Turtle walk: position, heading in radians (0 is up), segment length, stroke width. -/
partial def marks (p : Plant) (x y a len w : Float) : List Mark :=
  match p with
  | .stem q =>
    let x' := x + len * Float.sin a; let y' := y - len * Float.cos a
    .seg x y x' y' w :: marks q x' y' a len (w * 0.92)
  | .fork l r =>
    let spread := 0.42
    marks l x y (a - spread) (len * 0.8) (w * 0.8) ++ marks r x y (a + spread) (len * 0.8) (w * 0.8)
  | .leaf => [.leaf x y a (len * 0.5)]
  | .flower => [.bloom x y (len * 0.32)]

def drawPlant (p : Plant) : Html :=
  let ms := marks p 0 0 0 18 4
  let pts := ms.flatMap fun
    | .seg x1 y1 x2 y2 _ => [(x1, y1), (x2, y2)]
    | .leaf x y _ s => [(x - s, y - s), (x + s, y + s)]
    | .bloom x y s => [(x - 2 * s, y - 2 * s), (x + 2 * s, y + 2 * s)]
  let minX := pts.foldl (fun m (x, _) => min m x) (-30)
  let maxX := pts.foldl (fun m (x, _) => max m x) 30
  let minY := pts.foldl (fun m (_, y) => min m y) (-20)
  let potH : Float := 22
  let pad : Float := 6
  let w := maxX - minX + 2 * pad
  let h := -minY + potH + 2 * pad
  let tx := fun (x : Float) => x - minX + pad
  let ty := fun (y : Float) => y - minY + pad
  let stemColor := "hsl(100, 30%, 38%)"
  let drawn := ms.map fun
    | .seg x1 y1 x2 y2 sw => line (tx x1) (ty y1) (tx x2) (ty y2) stemColor sw
    | .leaf x y a s =>
      let deg := a * 180 / 3.14159265
      .element "ellipse" (attrs [("cx", fmt (tx x)), ("cy", fmt (ty y - s / 2)), ("rx", fmt (s * 0.45)),
        ("ry", fmt s), ("fill", "hsl(120, 45%, 45%)"),
        ("transform", s!"rotate({fmt deg} {fmt (tx x)} {fmt (ty y)})")]) #[]
    | .bloom x y s =>
      .element "g" #[] ((List.range 5).map (fun i =>
          let t := i.toFloat * 2 * 3.14159265 / 5
          circle (tx x + s * Float.cos t) (ty y + s * Float.sin t) s "hsl(330, 75%, 70%)") ++
        [circle (tx x) (ty y) (s * 0.7) "hsl(45, 95%, 60%)"]).toArray
  let pot := [
    .element "polygon" (attrs [("points",
      s!"{fmt (tx (-16))},{fmt (ty 0)} {fmt (tx 16)},{fmt (ty 0)} {fmt (tx 12)},{fmt (ty potH)} {fmt (tx (-12))},{fmt (ty potH)}"),
      ("fill", "hsl(18, 55%, 48%)")]) #[],
    rect (tx (-18)) (ty 0) 36 5 "hsl(18, 50%, 40%)" (rx := 2) ]
  svg w h (drawn ++ pot).toArray

instance : Draw Plant := ⟨drawPlant⟩

-- Up to 8 segments tall, branching at most 3 times on any path.
#draw_samples (fun p => Potted 8 3 p) 12 20

-- Taller and bushier.
#draw_samples (fun p => Potted 11 5 p) 8 40

end Specimen.Visual.Plants
