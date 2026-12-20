# Requirements on actual arguments

`import Specimen.Requirements` provides an experimental analysis backend over arbitrary input and
choice types. It is separate from the existing schedule-based `W.floor` derivation. It does not yet
extract expansions from inductives, replace emitted generators, or certify that an expansion describes
a Lean relation.

## Interface

`System I C` describes a finite expansion at each input `i : I`. Each rule records a choice `C`, a
nonnegative local resource cost, and a list of child input states. The choice can contain constructor
names, pivot keys, substitutions, or any other values chosen before recursion. A rank and a proof that
every child decreases it certify termination. This rank is independent of the resource being measured.

`system.requirement i : Option Nat` computes the minimum additive resource requirement. A rule costs
its local cost plus its children's requirements. An impossible child discards that rule. Alternatives
combine by minimum, and an empty feasible pool returns `none`, preserving impossibility instead of
turning it into a zero floor.

`system.alternatives i` retains all feasible rules and their child floors. `system.within i budget`
also removes rules that exceed the budget. `system.choose i budget` samples uniformly from these
instantiated rules; its result includes the choices and child floors for the caller to execute. Rules
with more viable instantiations therefore receive more total probability. This differs from first
weighting constructor names and then choosing their arguments.

The kernel-checked `System.requirement_eq` theorem states the recursive requirement equations. Its
proof establishes that the internal depth limit agrees at all depths beyond the supplied rank, so
`none` is not an arbitrary search timeout. `minimum_le` establishes that every feasible alternative
bounds the selected minimum from above. These are properties of the supplied expansion, not yet
soundness or completeness theorems about an external relation.

## Examples

`SpecimenTest/RequirementsTest.lean` contains:

* Perfect and AVL trees whose input state is `List α × Nat`, for arbitrary key type `α`. Each pivot
  alternative carries the actual key and gives the children the prefix and suffix around that key.
  Recursive requirements therefore reject pivots that leave too few keys. For a BST interpretation,
  the caller must supply distinct keys in their intended order.
* A typing example whose state is `List Ty × Ty`, with string-named atomic types and products.
  An atomic type is feasible precisely when it is in the context; a product requires both components.
  There are no numeric input arguments in this example.

Run `lake build SpecimenTest.RequirementsTest` to check the examples and the backend proofs.

## Integration boundary

The caller currently supplies the expansion and its rank proof. For automatic schedule extraction,
the missing interface is a finite and complete description of each early producer's choices, or a
certified symbolic summary replacing enumeration. An arbitrary `BacktrackGenFor` instance does not
provide that information: sampling it cannot establish that an argument is impossible. Likewise,
omitting valid rules from an expansion can produce a false impossibility result for the intended
relation. Sound and complete adapters must connect expansions to relation constructors before their
results are used to prune the existing derived generators.

The implementation enumerates alternatives recursively and has no memoization. Large intervals or
repeated states can be expensive. Symbolic interval summaries and memoization are complementary
optimizations; neither belongs in the generic state type. Cycles without a decreasing rank are not
supported by this exact backend and would need an analysis that retains an unknown result.
