# Backward requirements: theory experiments

The kernel-checked experiments are in `Specimen/Correctness/RequirementTheory.lean`.
Run `lake build Specimen.Correctness.RequirementTheory` to check them. This is theory only;
it does not change the emitted generators.

## Requirements and transfers

A requirement is a predicate on an arbitrary input state. Implication orders requirements by
strength. Pulling a requirement backward through an argument expression `f` is predicate preimage:
`pullback f q input = q (f input)`. Pullbacks compose through nested expressions and preserve
implication, without requiring any numeric inputs.

`Necessary p` packages a requirement `pre` with a proof `p input → pre input`. It supports
conjunction for premises, disjunction for alternative rules, and backward propagation. Its
`refute` theorem justifies pruning: failure of `pre` rules out `p`. An unknown operation can use
`True`, losing precision while retaining every valid state. A stronger condition is unsafe unless
this implication is proved.

The `allowed` predicate retains input-choice correlations: the original producer must permit a
choice and the downstream requirement must hold at the resulting input. `enabled` existentially
quantifies that choice. For a finite candidate list, `mem_filtered` proves filtering preserves
exactly the permitted candidates. For an abstract necessary summary, `necessary_choice_preserved`
proves filtering cannot exclude a valid original choice, although it may retain invalid ones.

For ordered domains, `lower_preimage` and `upper_preimage` give exact transfer rules when the
operation has the appropriate adjoint (a Galois connection). Monotonicity alone does not promise an
inverse or a compact bound representation.

## Experiments

1. **Intervals over any linear order.** Conjunction is represented exactly by intersecting intervals:
   the lower endpoint is the maximum lower bound, and the upper endpoint is the minimum upper bound.
   A half-open interval is inhabited exactly when its lower endpoint is strictly below its upper
   endpoint. This argument does not assume discrete or numeric keys.

2. **Discrete capacity and pivots.** With integer key endpoints, child capacities `L` and `R` imply
   exactly `lo + L ≤ k < hi − R`. A pivot exists exactly when `L + 1 + R ≤ hi − lo`.
   The examples cover negative keys, an asymmetric AVL-style branch, and an impossible branch.
   These capacity formulas are specific to discrete integer keys; they are not asserted for every
   ordered key type.

3. **Contexts and capabilities.** Available values are finite sets of an arbitrary element type.
   Simultaneous requirements combine by union. Pulling a requirement backward through insertion of
   a binder removes that binder from the required set. `pair_under_binder` composes both transfers.
   Alternative rules retain disjunction: needing either `read` or `write` is not the same as needing
   both. There is no numeric input or total order in this domain.

4. **Budget policies.** Existence of child budgets meeting both floors and a shared additive budget
   is equivalent to `1 + L + R ≤ budget`. Copying the remaining depth to both children instead
   requires `1 + max L R ≤ budget`. These are different transfer laws rather than one universal
   interpretation of a bound.

5. **Joint requirements.** `joint_requirements` eliminates pivot and budget-split choices from a rule
   that simultaneously carries interval bounds, arbitrary capability sets, a local binder, and an
   additive budget. The resulting parent condition is a conjunction of the width condition, the
   remaining capability requirement, and the budget bound. It is proved in both directions.

## What this establishes, and what remains

The examples support using predicates as the semantic interface and compact domain summaries as
proved representations. A single scalar floor would lose incomparable capability requirements and
correlations between a pivot and its child bounds. A practical analyzer should keep constructor
alternatives separate and combine independent domains as a product.

The theory alone does not automatically synthesize operation summaries or recursive invariants.
The follow-up [summary discovery example](Summary-discovery.md) now composes registered transfer
theorems automatically, emits a summary, and certifies its equivalence to the supplied feasibility
predicate. Applying that mechanism backward over extracted schedule steps remains a separate step.
Recursive requirements then need certified summaries or a fixed-point
analysis with a conservative unknown state. Restricting an actual producer also requires an adapter
that preserves its permitted choices; the theory does not yet supply that generator adapter or
prove an AVL generator sound or complete under the proposed transformation.
