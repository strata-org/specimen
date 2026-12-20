import Specimen
import Specimen.Visual

/-! # Mountain ranges (Dyck paths)

`Range h n path`: `path` is `n` steps up or down that start at height `h`, end at height 0 and
never go below it. Balanced parentheses, drawn as a skyline.

The three copies below are the same relation derived under different constructor weights
(`specimen.weightFn`), so the galleries show what weights alone do to a generator's output.
Every run succeeds whatever the weights: `up` and `down` are constructors, so a step that makes
the end unreachable is undone and the other step tried. -/

namespace Specimen.Visual.Mountains

open Specimen.Visual Svg ProofWidgets Lean Schedules

inductive Move where
  | up | down
  deriving BEq, Repr

inductive Flat : Nat → Nat → List Move → Prop where
  | done : Flat 0 0 []
  | up : Flat (h + 1) n p → Flat h (n + 1) (.up :: p)
  | down : Flat h n p → Flat (h + 1) (n + 1) (.down :: p)

inductive Alpine : Nat → Nat → List Move → Prop where
  | done : Alpine 0 0 []
  | up : Alpine (h + 1) n p → Alpine h (n + 1) (.up :: p)
  | down : Alpine h n p → Alpine (h + 1) (n + 1) (.down :: p)

inductive Rolling : Nat → Nat → List Move → Prop where
  | done : Rolling 0 0 []
  | up : Rolling (h + 1) n p → Rolling h (n + 1) (.up :: p)
  | down : Rolling h n p → Rolling (h + 1) (n + 1) (.down :: p)

/-- Climb four times as readily as descend. -/
def climbHeavy (ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if ctorName.getString! == "up" then 4 else 1

/-- Descend four times as readily as climb. -/
def descendHeavy (ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if ctorName.getString! == "down" then 4 else 1

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

set_option specimen.weightFn "Scoring.flatCtorWeight" in
derive_mutual (fun h n => ∃ (p : List Move), Flat h n p)

set_option specimen.weightFn "Specimen.Visual.Mountains.climbHeavy" in
derive_mutual (fun h n => ∃ (p : List Move), Alpine h n p)

set_option specimen.weightFn "Specimen.Visual.Mountains.descendHeavy" in
derive_mutual (fun h n => ∃ (p : List Move), Rolling h n p)

/-! ## Drawing -/

def heights (p : List Move) : List Nat :=
  p.foldl (fun hs m => hs ++ [match m with | .up => hs.getLastD 0 + 1 | .down => hs.getLastD 0 - 1]) [0]

def drawRange (hue : Nat) (p : List Move) : Html :=
  let hs := heights p
  let top := hs.foldl max 1
  let dx : Float := 9
  let dy : Float := 9
  let w := dx * p.length.toFloat
  let ht := dy * (top.toFloat + 1)
  let pts := hs.zipIdx.map fun (h, i) => (i.toFloat * dx, ht - h.toFloat * dy)
  let area := " ".intercalate ((pts ++ [(w, ht), (0, ht)]).map fun (x, y) => s!"{fmt x},{fmt y}")
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg w ht #[
      .element "polygon" (attrs [("points", area), ("fill", s!"hsla({hue}, 45%, 55%, 0.35)")]) #[],
      polyline pts s!"hsl({hue}, 55%, 50%)" 2,
      line 0 ht w ht faint 1 ],
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text s!"peak {top}"] ]

-- 24 steps each.
#draw_samples (fun p => Flat 0 24 p) 9 30 using drawRange 150
#draw_samples (fun p => Alpine 0 24 p) 9 30 using drawRange 215
#draw_samples (fun p => Rolling 0 24 p) 9 30 using drawRange 30

end Specimen.Visual.Mountains
