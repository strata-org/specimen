# Recursive input checks derived from inductive definitions

The following commands read the existing relations directly:

```lean
derive_recursive_check perfect from BalBSTTest.BalBST outputs [3] decreasing 2
derive_recursive_check avl from BalBSTTest.AVL outputs [3] decreasing 2
```

Argument 3 is the tree to generate. Argument 2 is its height, which must decrease on recursive
calls. The generated functions take `lo`, `hi`, and `height` and return a Boolean. Their generated
`relation_iff` theorems prove:

```text
a tree satisfying the original relation exists ↔ the input check returns true
```

See `Specimen/Correctness/RecursiveTreeSummary.lean`. Its tests confirm that a perfect tree of
height 3 needs at least seven keys, whereas an AVL tree of height 3 fits in four keys but not three.
The same tests run on translated key intervals. No node-count recurrence, width formula, or
feasibility theorem is supplied to the compiler.

## What is generated

1. Read constructor alternatives and their premises using `derive_relation_summary`.
2. Derive summaries for nonrecursive premise relations, such as `Between`.
3. Replace recursive relation queries with calls to the recursive input check.
4. Enumerate remaining Nat witnesses up to the maximum of the current inputs.
5. Prove that those finite bounds and the decreasing argument preserve the original constructor
   equation. If this proof does not close, reject the derivation and emit no final checker.
6. Apply the general well-founded recursion theorem to prove the complete check exact.

The witness bound is a proposed search bound, not an assumption about the relation. Its adequacy
must be proved separately for each derivation. A relation that requires an out-of-range witness is
rejected unless simplification eliminates that witness before enumeration. A nondecreasing branch
cannot simply be dropped without proving that the resulting equation is still equivalent.

## Generality and limits

The recursion engine in `Specimen/RecursiveSummary.lean` works on an arbitrary state type and uses
an explicit rank to justify recursion. The list-of-Booleans test demonstrates a nonnumeric state.
The automatic frontend in `Specimen/DeriveRecursiveCheck.lean` currently supports Nat inputs and
Nat constructor witnesses, with existentially hidden recursive outputs. It also supports direct
recursive propositions with no outputs, such as the Even example. Other witness types need finite
domain adapters; mutual recursion needs a shared state adapter. Unsupported cases are rejected.

These checks are finite searches over possible constructor arguments. They do not build the output
tree, but can be expensive, and currently have no memoization. They are not synthesized closed-form
arithmetic bounds. They do not automatically replace generator draws with tighter ranges.

## Connection to generation

The intended next use is to push the derived requirements back into an earlier draw. A finite
producer can filter its candidates using exact child input checks before choosing. A symbolic
interval summary can go further and replace a broad draw `[lo, hi)` with the tighter range
`[lo + leftNeed, hi - rightNeed)`. That transformation needs its own preservation proof and is not
installed in the emitter by this change.

## Verification

```sh
lake build Specimen.Correctness.RecursiveTreeSummary SpecimenTest.Correctness.RecursiveSummary
```

The tests include exact source-relation equivalences, executable boundary cases, rejection of an
insufficient witness bound, rejection of an unproved decreasing rank, and the generic engine on a
nonnumeric state. The tree examples print their correctness theorems' axioms to check that no
admitted proof is used.
