# Narrowing key draws with necessary bounds

Run `lake build SpecimenTest.Correctness.IntervalFloors SpecimenTest.Correctness.KeyBounds`.

A derived generator often draws a key `x` from a range and then hands intervals around `x` to later
premises: `[lo, x)` and `[x + 1, hi)` for a search tree. When each of those premises is known to
need at least some number of keys, those needs bound `x` before it is drawn, and the generator can
draw from the narrowed range instead of failing later. This uses only necessary bounds: it never
decides feasibility, and the generator's own checks stay in place for everything the bounds do
not express.

For example, a left child needing two keys and a right child needing one narrow `[10, 20)` to
`[12, 19)`. No candidate keys are enumerated; each bound is arithmetic on the endpoints.

## The pieces

All of it is in `Specimen.KeyDomain`, `Specimen.FloorRegistry` and `Specimen.DeriveKeyBounds`.

**Key types.** `Keys K` embeds keys into `Int` and steps `n` keys up from a key. Counting and all
bound arithmetic happen in `Int`, so each law is linear arithmetic. `Keys.Order` says the key
type's own `≤` and `<` agree with the embedding. Instances exist for `Nat`, `Int` and `Fin m`; a
new key type needs only these two instances.

**Ranges.** `KeyRange P` says a predicate on keys is exactly `lo ≤ x ∧ x < hi`. It is a class on
the predicate, so the key may be any argument of the producing relation.
`derive_key_range name from B` discovers what `B` means (via `derive_relation_summary`), finds the
argument that the meaning bounds on both sides, declares the instance and records the position.

**Capacities.** `derive_key_capacity name for R keys i j using f` proves by induction on `R` that
whenever `R` holds, its key interval `[arg i, arg j)` holds at least `f` keys. For a worker floor
derived with `specimen.deriveFloors`, the arguments `f` reads come from `w.floorRelArgs`; for any
other function, give them with `reading [p, …]`. `R` may have any arity and any number of outputs.

**Cuts.** A later premise whose key interval has `x + c` as an endpoint and needs `n` keys pulls
back to one bound on `x`:

| Premise's interval | Bound on `x` (`n > 0`) | `Cut` |
| --- | --- | --- |
| `[a, x + c)` | `a + n - c ≤ x` | `Cut.below a n c` |
| `[x + c, b)` | `x < b - n - c + 1` | `Cut.above b n c` |

A premise that needs no keys says nothing, since an empty interval need not be well formed.
`bounds` intersects the range with every cut, and `bounds_iff` proves the intersection exact.
`drawKey P cuts` samples uniformly from it and fails when it is empty.

## What is proved

* `drawKey_mem`, and `key_draw_sound` for `specimen.emitSound`: a narrowed draw only returns keys
  of its range, whatever the cuts. Tightened workers keep their soundness proofs.
* `Cut.below_holds`, `Cut.above_holds`: given a premise's capacity theorem, its cut holds at every
  key for which the premise can be satisfied.
* `drawKey_preserves`: a key in the range that meets every cut is inside the narrowed bounds. So
  narrowing never excludes a key that has valid children. The test files apply these three
  together to the AVL-with-parity example.

Narrowing changes sampling probabilities; it does not claim to preserve the distribution.

## How the emitter uses them

With `specimen.intervalFloors true` (and `specimen.emitBasalt`), the emitter looks at each key draw
`x ← B …` whose relation has a recorded range. It walks the later schedule steps and, for each
premise it can read, looks up a recorded capacity for the premise's relation and reads the
endpoints and floor arguments by position. Recursive calls and calls into a sibling of a mutual
block list only their inputs, so the outputs are put back at the callee's output positions first;
the derivation passes the emitter each sibling worker's relation and output positions. Generated,
delegated and checked premises all count.

A premise contributes nothing, losing precision but never a valid key, when:

* its relation has no recorded capacity,
* its other endpoint or its floor's arguments are not yet bound when `x` is drawn,
* neither endpoint has the form `x + c` (`x`, a successor of `x`, or `x` plus a literal).

## Examples

`SpecimenTest/Correctness/IntervalFloors.lean` (the original cases, ported):

* AVL with an extra parity restriction on keys: exact success probability at height 2, keys
  `[0,6)`, budget 2 rises from `29/108` to `119/375`, unchanged from the first implementation. The
  parity check still rejects where the floor cannot help.
* A prescribed tree shape as the floor's input instead of a height.

`SpecimenTest/Correctness/KeyBounds.lean` (cases the first implementation could not handle):

| Case | What it exercises | Untightened | Tightened |
| --- | --- | --- | --- |
| Red-black trees, `[0,7)`, black height 2 | five arguments, two outputs | `5/7` | `1` |
| Four increasing keys from `[0,6)` | key is the range relation's first argument; one child, above `x` | `101/720` | `1` |
| Three-node shape over `[-3,1)` | `Int` keys, negative endpoints | `3/4` | `1` |

## Where floors come from

A cut is only as strong as the floor behind it. With `specimen.deriveFloors`, Specimen derives each
worker's floor from its schedules (`Specimen.DeriveFloors`).

A structural floor counts a call only on smaller inputs of the same worker; a call into a sibling of
a mutual block, or at the inputs the rule was called at, counts nothing. Red-black trees show the
cost: a red node's children have its own black height and go to the block's other spec (root
colour given), so that floor is `1` from black height 1 on, where the true minimum is `2ⁿ - 1`.

Where a block has such calls (a self-call on constant arguments only does not count: there the
structural floor is exact at every input and cheaper), its floors are instead the least solution of
the block's floor equations, every call counting, computed by iteration from `0`: `W.floorFix k` is
the `k`th iterate. Each iterate is a lower bound, so any number of iterations is sound. For red-black
trees the least solution is exactly `2ⁿ - 1`.

### Iterations come from what the floor is compared with

Every rule that calls into the block costs at least one (each such call is size-consuming). So,
by induction on `k`, iterate `k` is at least `min(f, k)`, where `f` is the least solution. In
iterate `k + 1`, a rule without calls costs at least `f` already. A rule with calls reads its
callees at iterate `k`: if some callee's least solution is `k` or more, that callee contributes at
least `k`, and the rule's own `1` puts it past `k`; otherwise every callee contributes its least
solution, and the rule costs at least `f`. Every iterate is also at most `f`, so iterate `k` lies
between `min(f, k)` and `f`: it is `f` wherever `f < k`, and `k` or more elsewhere.

Every place generation reads a floor compares it with a number it knows, so it reads the iterate
past that number and decides exactly what the least solution decides, at any depth:

* a size split of `n` (`SizeSplit.draw`) reads iteration `n + 1`. A floor past `n` makes the split
  short whether it is `f` or `n + 1`, and floors up to `n` are exact;
* a key cut (`Cut.below a _ c`) compares the requirement with `count a (x + c)` for keys `x` below
  the range's `hi`, so it reads iteration `count a hi + c + 1` (`Cut.fuelBelow`; `Cut.fuelAbove`
  for `Cut.above`). A requirement past that empties the range either way.

So there is no depth limit on generation. `W.floor := W.floorFix F`, with `F =
specimen.floorFuel` (32), is only for reading the floor directly (`#eval`, a capacity's statement);
the generator never calls it. `SpecimenTest/Correctness/KeyBounds.lean` sets `F = 2`, which makes
`W.floor` `[0, 1, 3, 3, 3]`, and red-black generation at black height 4 on exactly 15 keys still
succeeds with probability 1.

The proofs take every iterate at once, which needs no monotonicity in the iterations:

* `W.floorFixSound`: whatever the worker returns at size `n`, every iterate is at most `n`;
  `W.floorSound` follows at `F`.
* `derive_key_capacity` on a fixpoint floor proves `capacity.fixSound`, every iterate a key
  capacity, for all specs of the relation in the block together (a rule's floor reads its
  siblings'), by one induction on the relation; `capacity.sound` follows at `F`.

Any function can still be given instead, with `reading [p, …]`; the command proves it against the
relation (unfolding it, then linear arithmetic per constructor), so a wrong floor is rejected.

## Size floors

Narrowing makes key draws succeed; the size budget is a separate resource. Under
`specimen.sizeSplit` a rule shares its size among its calls, first guaranteeing each its floor.
`size_floor` (in `Specimen.SizeFloors`) registers that floor for a relation, read at the
relation's own argument positions:

```lean
size_floor RB using rbNeed reading [3]
local size_floor AVL using needAVL reading [0, 1, 2]
```

One registration serves every size-consuming call to the relation: self-recursive calls and
calls into a sibling spec of a mutual block alike. A registered floor takes precedence over the
derived worker floor (`specimen.deriveFloors`). It replaces the `specimen.splitFloors` option,
which applied one function to whichever inputs the current spec had, and only to self-recursive
calls, so it could not serve red-black trees' two specs. A size floor is a strategy rather than a
claim, so nothing is proved, and `local` and `scoped` restrict it for comparing strategies.

With structural floors, red-black trees at black height 4 with keys `[0,15)` ran out of size in all
200 runs at size 15; with a hand-written floor registered as the size floor, or now with the
fixpoint floors derived, all 200 succeed.

## Limits

* A fixpoint floor's capacity is proved by induction on one relation, so a block whose floors read
  the floors of another relation's specs (mutually inductive relations) cannot use its floor as a
  key capacity yet; a hand-written floor can.
* Fixpoint floors are evaluated by recursion on the iteration count without memoization. Where
  calls only reach the same inputs along a chain that ends (red-black trees: red to black at one
  height, black to the height below), the recursion stops with the inputs, whatever the
  iteration. A block with a genuine cycle at the same inputs recurses as deep as the iteration,
  which is now the size, and branching calls along the cycle make that exponential.
* A cut needs an endpoint of the form `x + c` for a literal `c`. Endpoints such as `2 * x` or
  `x - 1` contribute nothing.
* Capacities are counts of keys in an interval. Other necessary summaries (parity, sets of
  capabilities) fit the same pull-back scheme but need their own domain and transfer laws; see
  [Requirement theory](Requirement-theory.md).
