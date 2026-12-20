import Specimen
import Specimen.Visual

/-! # Self-avoiding grid walks

`Walk n goal cur seen path`: `path` walks from `cur` to `goal` on the `n × n` grid with unit steps,
never revisiting a point in `seen`. Specimen derives the generator; nothing here is handwritten
sampling code. Two phrasings of the same walks are derived below, and their generators behave
very differently; see `Walk4`. -/

namespace Specimen.Visual.Walks

open Specimen.Visual Svg ProofWidgets Lean

inductive Lt : Nat → Nat → Prop where
  | zero : Lt 0 (m + 1)
  | succ : Lt n m → Lt (n + 1) (m + 1)

inductive Step : Nat → Nat × Nat → Nat × Nat → Prop where
  | east : Lt (x + 1) n → Step n (x, y) (x + 1, y)
  | west : Step n (x + 1, y) (x, y)
  | north : Lt (y + 1) n → Step n (x, y) (x, y + 1)
  | south : Step n (x, y + 1) (x, y)

inductive NotIn : Nat × Nat → List (Nat × Nat) → Prop where
  | nil : NotIn p []
  | cons : p ≠ q → NotIn p qs → NotIn p (q :: qs)

inductive Walk : Nat → Nat × Nat → Nat × Nat → List (Nat × Nat) → List (Nat × Nat) → Prop where
  | done : Walk n g g seen [g]
  | step : Step n cur nxt → NotIn nxt seen → Walk n g nxt (nxt :: seen) path →
      Walk n g cur seen (cur :: path)

/-- The same walks, with one constructor per direction. Specimen's generators backtrack across
constructors, so when a direction runs into the walk's own trail or a dead end, this phrasing
tries the other directions. With `Step` as a separate relation, the generator commits to the one
neighbour `Step` produced and fails when that neighbour fails. -/
inductive Walk4 : Nat → Nat × Nat → Nat × Nat → List (Nat × Nat) → List (Nat × Nat) → Prop where
  | done : Walk4 n g g seen [g]
  | east : Lt (x + 1) n → NotIn (x + 1, y) seen → Walk4 n g (x + 1, y) ((x + 1, y) :: seen) path →
      Walk4 n g (x, y) seen ((x, y) :: path)
  | west : NotIn (x, y) seen → Walk4 n g (x, y) ((x, y) :: seen) path →
      Walk4 n g (x + 1, y) seen ((x + 1, y) :: path)
  | north : Lt (y + 1) n → NotIn (x, y + 1) seen → Walk4 n g (x, y + 1) ((x, y + 1) :: seen) path →
      Walk4 n g (x, y) seen ((x, y) :: path)
  | south : NotIn (x, y) seen → Walk4 n g (x, y) ((x, y) :: seen) path →
      Walk4 n g (x, y + 1) seen ((x, y + 1) :: path)

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

derive_mutual
  (fun n g cur seen => ∃ (path : List (Nat × Nat)), Walk n g cur seen path)

derive_mutual
  (fun n g cur seen => ∃ (path : List (Nat × Nat)), Walk4 n g cur seen path)

/-- Draw a walk on an `n × n` lattice, coloured from start (blue) to goal (warm). -/
def drawWalk (n : Nat) (walls : List (Nat × Nat)) (path : List (Nat × Nat)) : Html :=
  let c : Float := 22
  let pad : Float := 12
  let side := pad * 2 + c * (n - 1).toFloat
  let pos : Nat × Nat → Float × Float := fun (x, y) => (pad + c * x.toFloat, side - pad - c * y.toFloat)
  let dots := (List.range n).flatMap fun x => (List.range n).map fun y =>
    let (px, py) := pos (x, y); circle px py 1.6 faint
  let blocks := walls.map fun (x, y) =>
    let (px, py) := pos (x, y); rect (px - c / 2 + 2) (py - c / 2 + 2) (c - 4) (c - 4) faint (rx := 3)
  let len := path.length
  let segs := (path.zip path.tail).zipIdx.map fun ((a, b), i) =>
    let (x1, y1) := pos a; let (x2, y2) := pos b
    line x1 y1 x2 y2 (ramp (i.toFloat / (max 1 (len - 2)).toFloat)) 4
  let ends := match path.head?, path.getLast? with
    | some s, some e => let (sx, sy) := pos s; let (ex, ey) := pos e
        [circle sx sy 5 (ramp 0), circle ex ey 5 (ramp 1)]
    | _, _ => []
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg side side (blocks ++ dots ++ segs ++ ends).toArray,
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text s!"{len - 1} steps"] ]

/-- Walls for the maze samples. They go straight into `seen`, so the walk treats them as already
visited: no new relation is needed. -/
def walls : List (Nat × Nat) := [(1, 1), (1, 2), (1, 3), (3, 0), (3, 1), (3, 3), (3, 4), (4, 3)]

-- One `Step` relation: the generator commits to a single neighbour, so most runs walk into
-- their own trail and fail. The header counts those failures.
#draw_samples (fun p => Walk 4 (3, 3) (0, 0) [(0, 0)] p) 12 20 using drawWalk 4 []

-- One constructor per direction: the generator backtracks, and every run succeeds.
#draw_samples (fun p => Walk4 6 (5, 5) (0, 0) [(0, 0)] p) 12 40 using drawWalk 6 []

-- A maze: the same derived generator, with the walls passed in as already visited.
#draw_samples (fun p => Walk4 6 (5, 5) (0, 0) ((0, 0) :: walls) p) 12 40 using drawWalk 6 walls

end Specimen.Visual.Walks
