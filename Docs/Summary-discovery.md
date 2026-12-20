# An executable automatic summary discovery example

## Start from an inductive definition

The new command reads the relation itself. See
`SpecimenTest/Correctness/DeriveRelationSummary.lean`:

```lean
inductive Lunch (pantry : Finset String) : String → Prop where
  | cheese : "cheese" ∈ pantry → Lunch pantry "cheese sandwich"
  | tuna : "tuna" ∈ pantry → Lunch pantry "tuna sandwich"
  | hummus : "hummus" ∈ pantry → Lunch pantry "hummus sandwich"

derive_relation_summary hasLunch from Lunch outputs [1]
```

`outputs [1]` says the second argument is something to generate. The question is therefore:
"Does any sandwich satisfy `Lunch pantry sandwich`?" No separate conditions or proposed answer
are supplied. The tool reads the three constructors and produces:

```text
hasLunch pantry =
  "cheese" ∈ pantry OR "tuna" ∈ pantry OR "hummus" ∈ pantry
```

It also proves `hasLunch.relation_iff`: a lunch exists exactly when the result holds. Keeping all
arguments as inputs (`outputs []`) instead produces the condition for each particular sandwich.
The tests include a second relation that calls Lunch; it reuses the discovered summaries automatically.
They also cover arbitrary element types, multiple generated arguments, empty relations, and a pivot
relation whose constructor constraints reduce to a width bound.

The commented `SandwichSummaryDemo.lean` now uses this command on its `Recipe` inductive and applies
the result to its generator. Run it with `lake env lean Specimen/Correctness/SandwichSummaryDemo.lean`.

For recursive relations the command can produce an exact equation for one constructor layer, while
leaving recursive premises in the answer. `Specimen/Correctness/AVLInputsSummary.lean` demonstrates
this on the existing AVL definition. It is **not** a derived closed key-width test. Recursive results
are reported as such and are not registered as simplification rules, avoiding infinite unfolding.
Nonrecursive results are registered for subsequent relation summaries.

Check the direct extraction tests with:

```sh
lake build SpecimenTest.Correctness.DeriveRelationSummary
```

## Earlier example: supply a predicate explicitly

For an applied before/after generator comparison, start with:

```sh
lake env lean Specimen/Correctness/AppliedSummaryDemo.lean
```

It prints the root keys considered by a perfect-tree generator before and after applying the
discovered pivot predicate. With three keys, the predicate removes the two bad root choices and
raises success from exactly `1/3` to `1`. With seven keys, success rises from `1/63` to `1`.
Both generators run the same recursive code; one filters pivot candidates with the generated
predicate before sampling. No retries are used. An exactness theorem certifies that the filter is
equivalent to the supplied child-capacity condition. This is a standalone demonstration generator,
not a change to `derive_mutual`.

Run:

```sh
lake build SpecimenTest.Correctness.DiscoverSummary
lake env lean SpecimenTest/Correctness/DiscoverSummary.lean
```

The example supplies only a rule's feasibility constraints:

```lean
discover_summary node := fun (lo hi : Int) (left right budget : Nat)
    (a b ctx : Finset String) (binder : String) =>
  ∃ k, childCapacity lo hi k left right ∧
    needs (a ∪ b) (insert binder ctx) ∧
    ∃ l r, left ≤ l ∧ right ≤ r ∧ 1 + l + r ≤ budget
```

There is no supplied target predicate, pivot witness, split witness, or proof for the complete rule.
The command discovers:

```text
left + 1 + right ≤ hi − lo
∧ (needs (a.erase binder) ctx ∧ needs (b.erase binder) ctx)
∧ 1 + left + right ≤ budget
```

The original pivot and two child budget variables have all disappeared. The remaining predicate
checks only the parent inputs. For example, it rejects a width-four interval with child capacities
two and two even when the size budget is 100. Another check accepts negative key endpoints and
discharges a local capability supplied by the binder.

The command emits three declarations:

* `node.source`: the input predicate;
* `node`: the discovered predicate;
* `node.exact`: a kernel-checked equivalence between the two at every input.

Definitions of the expected summary appear only in regression assertions after discovery. They do
not guide synthesis. The command rejects unresolved metavariables and admitted proof terms.

## How the discovery works

`Specimen/DiscoverSummary.lean` uses Lean's proof-producing simplifier to compose transfer laws
registered with `@[summary_rule]`, alongside ordinary logical simplification. The independent
primitive library in `Specimen/SummaryTransfers.lean` contains capacity elimination, additive split
elimination, context insertion, union, and existential normalization laws. It does not register
`joint_requirements`, the earlier theorem for a complete combined rule.

This is automatic composition and normalization of known transfer laws, not invention of new laws.
An operation needs a primitive theorem before it can be summarized more precisely. Constraints for
unknown operations remain unchanged, retaining exactness rather than guessing.

## Other examples using the same engine

`contextRule` handles two nested binders and alternative rules. Its automatically generated result
retains the disjunction and removes each binder only from the premises in its scope:

```text
(needs ((a.erase x).erase y) ctx ∧ needs (b.erase y) ctx) ∨ needs c ctx
```

`polyContext` works over an arbitrary element type with decidable equality, without numeric input
arguments. `opaqueRule` verifies that an unrecognized predicate survives discovery. `opaqueUniverse`
checks that higher-universe input types are supported. The tests also inspect the generated
equivalence theorems' axioms.

## Current boundary

For `discover_summary`, the caller supplies the feasibility predicate. The newer
`derive_relation_summary` extracts it from constructors instead. Neither command extracts generator
schedules, infers recursive invariants, or installs transformed
generators. Exact normalization can leave residual existentials when the transfer library does not
cover a constraint. These boundaries are visible in the generated predicate and its exactness
theorem.
