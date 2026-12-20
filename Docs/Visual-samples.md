# Drawing samples in the infoview

`Specimen.Visual` adds one command that runs a derived generator and draws its samples as SVG in
the Lean infoview:

```lean
import Specimen.Visual

#draw_samples (fun p => Walk4 6 (5, 5) (0, 0) [(0, 0)] p) 12 40 using drawWalk 6 []
--            relation to generate for                    runs size  drawing function
```

`count` defaults to 12 and `size` to 5. Without `using`, the value's `Draw` instance draws it.
The header reports how many runs failed inside the generator, so the gallery shows a
generator's failure rate as well as what it produces. Each run is seeded separately and the
base seed comes from the clock, so re-elaborating draws fresh samples.

`Specimen.Visual.Svg` has small helpers (`svg`, `rect`, `line`, `circle`, `text`, `polyline`,
`ramp`) that default to the editor theme's colours.

## Examples

Open any of these in the editor and put the cursor on a `#draw_samples` line.

| File | Relation | What it shows |
| --- | --- | --- |
| `Specimen/Visual/Walks.lean` | self-avoiding walks on an n × n grid, and the same walks with walls | Two phrasings of one relation. With a separate `Step` relation the generator commits to one neighbour and almost never finishes (about 1 in 300 runs on 3 × 3). With one constructor per direction it backtracks across constructors and succeeds every time. Walls are passed in as already visited. |
| `Specimen/Visual/Terms.lean` | `HasType Γ e τ` for a lambda calculus with ℕ, 𝔹, `if` and `+` | Syntax trees coloured by each node's type in context, so ill-typed output would stand out. All sampled terms check against an independent `infer`. |
| `Specimen/Visual/Mondrian.lean` | `Tiles w h p`, exact tilings of a w × h grid by recursive cuts | Uses a custom constructor weight (`specimen.weightFn`) to cut more often than the default. The generator splits its size budget across the two halves of a cut, so larger sizes give more tiles. |
| `Specimen/Visual/Grids.lean` | `Fill rule w n acc out`, filling a grid cell by cell under a neighbour rule | Graph colourings (3 colours on the grid graph, 4 on the king's-move graph) and 4 × 4 Latin squares. Cells that break the rule would get a red outline. Picking each cell's symbol once fails on the king's-move graph (about 1 run in 6 on 4 × 4) and on about 4 in 10 Latin squares; `Fill4`, with one constructor per symbol, backtracks and always succeeds. |
| `Specimen/Visual/Mountains.lean` | Dyck paths: up and down steps that end at height 0 and never go below it | One relation derived three times under different `specimen.weightFn`s. Mean peak height for 24 steps is about 4.8 with flat weights, 9.5 when climbing is favoured and 2.3 when descending is. |
| `Specimen/Visual/RedBlack.lean` | `RB lo hi c n t`, red-black trees with black height `n` over keys `[lo, hi)` | Red and black nodes, checked by an independent validator. The same relation derived loose and with `specimen.intervalFloors` and a hand-written key floor: loose generation fails about half its runs at black height 3 on `[0,24)`; with derived (fixpoint) floors as key capacity and size floor, narrowed generation never fails, even with exactly the 15 keys and size 15 black height 4 needs. |
| `Specimen/Visual/Plants.lean` | `Grows h f p`, plants under a height ceiling with a branching limit | Turtle-graphics plants with leaves and flowers. A custom weight keeps them growing; with the default weights most samples are a bare leaf. |
| `Specimen/Visual/Braids.lean` | `Braid k cur goal word`, exactly `k` crossings of four strands from one order to another | Pure braids, where every strand returns home, and braids that rotate the strands. One constructor per crossing makes the generator search, and every run succeeds. |
| `Specimen/Visual/Tetrominoes.lean` | `Tiling w h filled pieces`, exact covers of a board by tetrominoes | All 19 orientations are constructors, so the generator backtracks through a full search. It covers 6 × 4 boards and an 8 × 8 board with the centre blocked out every time. |

## A Plausible pitfall this works around

`Plausible.Gen.run` advances the global random generator only when a run succeeds. In a loop
that catches failures, one failure therefore makes every later run replay the same seed and
fail the same way. `Specimen.Visual.runSeeded` runs a generator from an explicit seed instead.

## Lessons from the examples

* Specimen's generators backtrack across the constructors of the relation being generated, not
  into the choices a separate sub-relation made. Walks, colourings, Latin squares, braids and
  tilings all become reliable once each choice is a constructor of the main relation.
* Generators split their size budget between recursive calls, so relations with two recursive
  premises (tilings, trees, plants) need a larger size than their depth suggests.
* `specimen.weightFn` accepts a function defined in the same file, and a weight function can
  look at the constructor's name (`ctorName.getString!`) to favour particular constructors.
