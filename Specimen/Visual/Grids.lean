import Specimen
import Specimen.Visual

/-! # Grid colourings and Latin squares

`Fill rule w n acc out` fills `n` more cells of a `w`-wide grid in reading order. `acc` holds the
cells filled so far, most recent first. Each new cell takes a symbol that `rule` does not forbid,
given what is already placed:

* `rook`: differ from the left and upper neighbours (a proper colouring of the grid graph),
* `king`: also differ from both upper diagonals (the king's-move graph, which needs 4 colours),
* `latin`: differ from every symbol already in the same row and column.

`Choose bad s` has one constructor per symbol, so the derived generator backtracks across the
symbols that are still allowed. It does not backtrack into cells already placed: when a cell has
no allowed symbol the run fails, and the header counts it. `Fill4` below makes the symbol a choice
of constructor instead, which does backtrack. -/

namespace Specimen.Visual.Grids

open Specimen.Visual Svg ProofWidgets Lean

inductive Sym where
  | a | b | c | d
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Rule where
  | rook3 | king4 | latin4
  deriving BEq, DecidableEq, Repr

/-- Symbols a rule may use. Unused symbols are forbidden outright. -/
def Rule.unused : Rule → List Sym
  | .rook3 => [.d]
  | _ => []

/-- Symbols the next cell may not take. `acc` is most-recent-first, so the cell at offset `j`
back from the new one is `acc[j - 1]`. -/
def forbidden (r : Rule) (w : Nat) (acc : List Sym) : List Sym :=
  let i := acc.length
  let col := i % w
  let back (j : Nat) : List Sym := (acc[j - 1]?).toList
  let left := if col > 0 then back 1 else []
  let up := if i ≥ w then back w else []
  let diag := (if i ≥ w && col > 0 then back (w + 1) else []) ++
              (if i ≥ w && col + 1 < w then back (w - 1) else [])
  let row := (List.range col).flatMap fun j => back (j + 1)
  let column := (List.range (i / w)).flatMap fun k => back (w * (k + 1))
  r.unused ++ match r with
  | .rook3 => left ++ up
  | .king4 => left ++ up ++ diag
  | .latin4 => row ++ column

inductive NotInS : Sym → List Sym → Prop where
  | nil : NotInS s []
  | cons : s ≠ t → NotInS s ts → NotInS s (t :: ts)

inductive Choose : List Sym → Sym → Prop where
  | a : NotInS .a bad → Choose bad .a
  | b : NotInS .b bad → Choose bad .b
  | c : NotInS .c bad → Choose bad .c
  | d : NotInS .d bad → Choose bad .d

inductive Fill : Rule → Nat → Nat → List Sym → List Sym → Prop where
  | done : Fill r w 0 acc acc
  | cell : Choose (forbidden r w acc) s → Fill r w n (s :: acc) out → Fill r w (n + 1) acc out

/-- The same grids with the symbol chosen by `Fill4`'s own constructors. A failure further on now
backtracks into this cell's other symbols, so the generator searches instead of guessing once. -/
inductive Fill4 : Rule → Nat → Nat → List Sym → List Sym → Prop where
  | done : Fill4 r w 0 acc acc
  | a : NotInS .a (forbidden r w acc) → Fill4 r w n (.a :: acc) out → Fill4 r w (n + 1) acc out
  | b : NotInS .b (forbidden r w acc) → Fill4 r w n (.b :: acc) out → Fill4 r w (n + 1) acc out
  | c : NotInS .c (forbidden r w acc) → Fill4 r w n (.c :: acc) out → Fill4 r w (n + 1) acc out
  | d : NotInS .d (forbidden r w acc) → Fill4 r w n (.d :: acc) out → Fill4 r w (n + 1) acc out

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

derive_mutual
  (fun r w n acc => ∃ (out : List Sym), Fill r w n acc out)

derive_mutual
  (fun r w n acc => ∃ (out : List Sym), Fill4 r w n acc out)

/-! ## Drawing -/

def symColor : Sym → String
  | .a => "hsl(355, 70%, 58%)"
  | .b => "hsl(205, 70%, 52%)"
  | .c => "hsl(45, 90%, 55%)"
  | .d => "hsl(150, 50%, 45%)"

def symLabel : Sym → String
  | .a => "1" | .b => "2" | .c => "3" | .d => "4"

/-- Draw a filled grid (given most-recent-first). Cells that break the rule get a red outline;
there should be none, which is the point of drawing them. -/
def drawGrid (r : Rule) (w : Nat) (labels : Bool) (out : List Sym) : Html :=
  let cells := out.reverse
  let u : Float := 26
  let h := (cells.length + w - 1) / w
  let bad := (List.range cells.length).filter fun i =>
    let before := (cells.take i).reverse
    match cells[i]? with
    | some s => (forbidden r w before).contains s
    | none => false
  let rs := cells.zipIdx.flatMap fun (s, i) =>
    let x := (i % w).toFloat * u; let y := (i / w).toFloat * u
    let broken := bad.contains i
    [rect (x + 1.5) (y + 1.5) (u - 3) (u - 3) (symColor s) (if broken then "#ff2d2d" else "none") (if broken then 3 else 0) (rx := 4)] ++
    (if labels then [text (x + u / 2) (y + u / 2 + 4.5) (symLabel s) "#fff" 13 (weight := "bold")] else [])
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg (w.toFloat * u) (h.toFloat * u) rs.toArray,
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text (if bad.isEmpty then "no conflicts" else s!"{bad.length} conflicts")] ]

-- Three colours, neighbours differ. Two forbidden neighbours never use up three colours, so
-- guessing each cell once always works.
#draw_samples (fun g => Fill .rook3 6 36 [] g) 12 40 using drawGrid .rook3 6 false

-- Four colours on the king's-move graph, guessing each cell once. Four earlier neighbours can use
-- up all four colours: about 1 run in 6 succeeds on 4 × 4, and 3 in 100 on 6 × 6.
#draw_samples (fun g => Fill .king4 4 16 [] g) 12 40 using drawGrid .king4 4 false

-- The same rule through `Fill4`, which backtracks: every run succeeds on 6 × 6.
#draw_samples (fun g => Fill4 .king4 6 36 [] g) 12 40 using drawGrid .king4 6 false

-- 4 × 4 Latin squares: every row and column holds each symbol once. Guessing once succeeds a
-- little over half the time; backtracking always does.
#draw_samples (fun g => Fill .latin4 4 16 [] g) 12 20 using drawGrid .latin4 4 true
#draw_samples (fun g => Fill4 .latin4 4 16 [] g) 12 20 using drawGrid .latin4 4 true

end Specimen.Visual.Grids
