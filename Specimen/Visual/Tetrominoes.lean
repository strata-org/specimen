import Specimen
import Specimen.Visual

/-! # Tetromino tilings

`Tiling w h filled pieces`: `pieces` covers every cell of a `w × h` board that `filled` leaves
empty, without overlap, using the 19 orientations of the seven tetrominoes. The next piece always
covers the first empty cell in reading order, so each orientation is listed with that cell as its
anchor and offsets to its other three cells.

Every orientation is a constructor of `Tiling`. When the board can no longer be finished, the
derived generator backtracks into other orientations for earlier pieces, so it runs a full
search for an exact cover instead of placing pieces once and hoping. -/

namespace Specimen.Visual.Tetrominoes

open Specimen.Visual Svg ProofWidgets Lean

inductive Shape where
  | iH | iV | o | tD | tU | tR | tL | sH | sV | zH | zV | l1 | l2 | l3 | l4 | j1 | j2 | j3 | j4
  deriving BEq, DecidableEq, Repr

/-- Offsets of an orientation's cells from its anchor, as `(dx, dy)`. -/
def Shape.offsets : Shape → List (Int × Nat)
  | .iH => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | .iV => [(0, 0), (0, 1), (0, 2), (0, 3)]
  | .o => [(0, 0), (1, 0), (0, 1), (1, 1)]
  | .tD => [(0, 0), (1, 0), (2, 0), (1, 1)]
  | .tU => [(0, 0), (-1, 1), (0, 1), (1, 1)]
  | .tR => [(0, 0), (0, 1), (1, 1), (0, 2)]
  | .tL => [(0, 0), (-1, 1), (0, 1), (0, 2)]
  | .sH => [(0, 0), (1, 0), (-1, 1), (0, 1)]
  | .sV => [(0, 0), (0, 1), (1, 1), (1, 2)]
  | .zH => [(0, 0), (1, 0), (1, 1), (2, 1)]
  | .zV => [(0, 0), (-1, 1), (0, 1), (-1, 2)]
  | .l1 => [(0, 0), (0, 1), (0, 2), (1, 2)]
  | .l2 => [(0, 0), (1, 0), (2, 0), (0, 1)]
  | .l3 => [(0, 0), (1, 0), (1, 1), (1, 2)]
  | .l4 => [(0, 0), (-2, 1), (-1, 1), (0, 1)]
  | .j1 => [(0, 0), (0, 1), (0, 2), (-1, 2)]
  | .j2 => [(0, 0), (0, 1), (1, 1), (2, 1)]
  | .j3 => [(0, 0), (1, 0), (0, 1), (0, 2)]
  | .j4 => [(0, 0), (1, 0), (2, 0), (2, 1)]

/-- The first empty cell in reading order (`filled.length` when the board is full). -/
def firstEmpty (filled : List Bool) : Nat := filled.findIdx (! ·)

/-- The board cells an orientation would cover at the first empty cell, if they are all on the
board and empty. -/
def cellsOf (w h : Nat) (filled : List Bool) (s : Shape) : Option (List Nat) :=
  let a := firstEmpty filled
  s.offsets.mapM fun (dx, dy) => do
    let x : Int := (a % w : Nat) + dx
    let y := a / w + dy
    guard (0 ≤ x ∧ x < w ∧ y < h)
    let i := y * w + x.toNat
    guard (filled[i]? == some false)
    return i

def fits (w h : Nat) (filled : List Bool) (s : Shape) : Bool := (cellsOf w h filled s).isSome

def put (w h : Nat) (filled : List Bool) (s : Shape) : List Bool :=
  match cellsOf w h filled s with
  | some cs => cs.foldl (fun f i => f.set i true) filled
  | none => filled

def full (filled : List Bool) : Bool := filled.all id

inductive Tiling : Nat → Nat → List Bool → List Shape → Prop where
  | done : full filled = true → Tiling w h filled []
  | iH : fits w h filled .iH = true → Tiling w h (put w h filled .iH) rest →
      Tiling w h filled (.iH :: rest)
  | iV : fits w h filled .iV = true → Tiling w h (put w h filled .iV) rest →
      Tiling w h filled (.iV :: rest)
  | o : fits w h filled .o = true → Tiling w h (put w h filled .o) rest →
      Tiling w h filled (.o :: rest)
  | tD : fits w h filled .tD = true → Tiling w h (put w h filled .tD) rest →
      Tiling w h filled (.tD :: rest)
  | tU : fits w h filled .tU = true → Tiling w h (put w h filled .tU) rest →
      Tiling w h filled (.tU :: rest)
  | tR : fits w h filled .tR = true → Tiling w h (put w h filled .tR) rest →
      Tiling w h filled (.tR :: rest)
  | tL : fits w h filled .tL = true → Tiling w h (put w h filled .tL) rest →
      Tiling w h filled (.tL :: rest)
  | sH : fits w h filled .sH = true → Tiling w h (put w h filled .sH) rest →
      Tiling w h filled (.sH :: rest)
  | sV : fits w h filled .sV = true → Tiling w h (put w h filled .sV) rest →
      Tiling w h filled (.sV :: rest)
  | zH : fits w h filled .zH = true → Tiling w h (put w h filled .zH) rest →
      Tiling w h filled (.zH :: rest)
  | zV : fits w h filled .zV = true → Tiling w h (put w h filled .zV) rest →
      Tiling w h filled (.zV :: rest)
  | l1 : fits w h filled .l1 = true → Tiling w h (put w h filled .l1) rest →
      Tiling w h filled (.l1 :: rest)
  | l2 : fits w h filled .l2 = true → Tiling w h (put w h filled .l2) rest →
      Tiling w h filled (.l2 :: rest)
  | l3 : fits w h filled .l3 = true → Tiling w h (put w h filled .l3) rest →
      Tiling w h filled (.l3 :: rest)
  | l4 : fits w h filled .l4 = true → Tiling w h (put w h filled .l4) rest →
      Tiling w h filled (.l4 :: rest)
  | j1 : fits w h filled .j1 = true → Tiling w h (put w h filled .j1) rest →
      Tiling w h filled (.j1 :: rest)
  | j2 : fits w h filled .j2 = true → Tiling w h (put w h filled .j2) rest →
      Tiling w h filled (.j2 :: rest)
  | j3 : fits w h filled .j3 = true → Tiling w h (put w h filled .j3) rest →
      Tiling w h filled (.j3 :: rest)
  | j4 : fits w h filled .j4 = true → Tiling w h (put w h filled .j4) rest →
      Tiling w h filled (.j4 :: rest)

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

derive_mutual
  (fun w h filled => ∃ (pieces : List Shape), Tiling w h filled pieces)

/-! ## Drawing -/

def Shape.color : Shape → String
  | .iH | .iV => "hsl(185, 65%, 50%)"
  | .o => "hsl(50, 90%, 55%)"
  | .tD | .tU | .tR | .tL => "hsl(285, 50%, 58%)"
  | .sH | .sV => "hsl(130, 50%, 48%)"
  | .zH | .zV => "hsl(355, 70%, 58%)"
  | .l1 | .l2 | .l3 | .l4 => "hsl(28, 85%, 55%)"
  | .j1 | .j2 | .j3 | .j4 => "hsl(220, 65%, 58%)"

/-- Replay the pieces onto the starting board: each covered cell's piece number and shape. -/
def placements (w h : Nat) (start : List Bool) (pieces : List Shape) : List (Nat × Nat × Shape) := Id.run do
  let mut filled := start
  let mut out := []
  for (s, k) in pieces.zipIdx do
    if let some cs := cellsOf w h filled s then
      out := out ++ cs.map (·, k, s)
      filled := put w h filled s
  return out

def drawTiling (w h : Nat) (blocked : List Nat) (pieces : List Shape) : Html :=
  let u : Float := 22
  let g : Float := 1.5
  let ps := placements w h ((List.range (w * h)).map blocked.contains) pieces
  let owner := fun (i : Nat) => (ps.find? (·.1 == i)).map (·.2.1)
  let cells := ps.map fun (i, k, s) =>
    let x := (i % w).toFloat * u; let y := (i / w).toFloat * u
    -- Inset only on sides that border another piece or the board edge, so each piece reads as one.
    let same := fun (j : Option Nat) => j.bind owner == some k
    let l := if i % w > 0 && same (some (i - 1)) then 0 else g
    let r := if i % w + 1 < w && same (some (i + 1)) then 0 else g
    let t := if i ≥ w && same (some (i - w)) then 0 else g
    let b := if i + w < w * h && same (some (i + w)) then 0 else g
    rect (x + l) (y + t) (u - l - r) (u - t - b) s.color
  let walls := blocked.map fun i =>
    rect ((i % w).toFloat * u + g) ((i / w).toFloat * u + g) (u - 2 * g) (u - 2 * g) faint (rx := 3)
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg (w.toFloat * u) (h.toFloat * u) (walls ++ cells).toArray,
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text s!"{pieces.length} pieces"] ]

def board (w h : Nat) (blocked : List Nat := []) : List Bool :=
  (List.range (w * h)).map blocked.contains

-- A 6 × 4 board.
#draw_samples (fun ps => Tiling 6 4 (board 6 4) ps) 12 12 using drawTiling 6 4 []

-- An 8 × 8 board with the four centre cells blocked out.
#draw_samples (fun ps => Tiling 8 8 (board 8 8 [27, 28, 35, 36]) ps) 6 20 using drawTiling 8 8 [27, 28, 35, 36]

end Specimen.Visual.Tetrominoes
