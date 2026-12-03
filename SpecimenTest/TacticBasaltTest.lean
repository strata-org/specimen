import Specimen
import Specimen.Basalt

/-! Under `specimen.emitBasalt`, `specimen_test` and the `specimen` tactic run their harness as a
Basalt generator at `Specimen.Sampler`: hypotheses come from `BacktrackGenFor`, unconstrained
variables from `Basalt.ArbitrarySized`, with no Plausible bridge in between. -/

namespace TacticBasaltTest

set_option specimen.testSeed 20261202
set_option specimen.emitBasalt true

/-- A type whose two generators disagree: Plausible's only ever draws `red`, Basalt's only `green`.
    The property below holds of every draw from Basalt's and of none from Plausible's, so it tells
    the two harnesses apart. -/
inductive Color where
  | red | green
  deriving Repr, DecidableEq

instance : Plausible.Arbitrary Color := ⟨pure .red⟩
instance : Plausible.Shrinkable Color := ⟨fun _ => []⟩
instance : Basalt.ArbitrarySized Color := ⟨fun _ => pure .green⟩

/-- info: 100 tests passed (0 discarded) -/
#guard_msgs (info, drop warning, substring := true) in
specimen_test (∀ c : Color, c = .green)

-- A premise that is not an inductive (`≤`) inside the relation: only the Basalt path derives a
-- generator for `Sorted`.
inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one : Sorted [x]
  | cons : x ≤ y → Sorted (y :: l) → Sorted (x :: y :: l)

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: ins x l

/-- info: 100 tests passed -/
#guard_msgs (info, drop warning, substring := true) in
specimen_test (∀ m : List Nat, ∀ a : Nat, Sorted m → Sorted (ins a m))

/--
error: Found counter-example!
  m : List Nat := [0]
  a : Nat := 1
-/
#guard_msgs (error, drop info, drop warning, substring := true) in
specimen_test (∀ m : List Nat, ∀ a : Nat, Sorted m → Sorted (a :: m))

-- A hypothesis with a constructor in an argument is drawn as a fresh list and matched against
-- `a :: m`; the shrinker re-checks it over `a` and `m` themselves.
/-- tests passed -/
#guard_msgs (info, drop warning, substring := true) in
specimen_test (∀ a : Nat, ∀ m : List Nat, Sorted (a :: m) → Sorted (ins a m))

/--
error: Found counter-example!
  a : Nat := 0
  b : Nat := 1
  m : List Nat := []
-/
#guard_msgs (error, drop info, drop warning, substring := true) in
specimen_test (∀ a b : Nat, ∀ m : List Nat, Sorted (a :: b :: m) → Sorted (b :: a :: m))

-- The tactic takes the same path.
/-- info: 100 tests passed -/
#guard_msgs (info, drop warning, substring := true) in
example (m : List Nat) (a : Nat) (h : Sorted m) : Sorted (ins a m) := by
  specimen
  sorry

-- Inside an induction whose hypothesis is a `∀`, the hypothesis is left out of the test, and said so.
/--
info: specimen: tested without ih (∀-hypotheses it cannot generate or check)
-/
#guard_msgs (info, drop warning, substring := true) in
example : ∀ l x, Sorted l → Sorted (ins x l) := by
  intro l
  induction l with
  | nil => sorry
  | cons y l ih =>
    intro x h
    specimen
    sorry

/-- An insertion that forgets to recurse. -/
def insOnce (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: x :: l

-- A counterexample found without `ih`: `ih` is tested at it, holds, and the counterexample stands.
/--
warning: specimen: tested without ih; it holds at this counterexample (tested), so the counterexample stands
-/
#guard_msgs (warning, drop error, drop info, substring := true) in
example : ∀ l x, Sorted l → Sorted (insOnce x l) := by
  intro l
  induction l with
  | nil => sorry
  | cons y l ih =>
    intro x h
    specimen
    sorry

-- A counterexample that violates a dropped hypothesis is reported as spurious. `y ∈ l` is
-- `Membership.mem`, tested as the inductive `List.Mem` it unfolds to.
/--
warning: specimen: tested without hall, which is FALSE at this counterexample
-/
#guard_msgs (warning, drop error, drop info, substring := true) in
example (l : List Nat) (x : Nat) (hall : ∀ y, y ∈ l → x ≤ y) (h : Sorted l) : Sorted (x :: l) := by
  specimen
  sorry

-- Membership, and a second command reusing the `List.Mem` producers the first derived.
/-- error: Found counter-example! -/
#guard_msgs (error, drop info, drop warning, substring := true) in
specimen_test (∀ y : Nat, ∀ l : List Nat, y ∈ l → 1 ≤ y)

/-- tests passed -/
#guard_msgs (info, drop warning, substring := true) in
specimen_test (∀ y : Nat, ∀ l : List Nat, y ∈ l → y ∈ l ++ [3])

-- The machine-readable verdict: a spurious counterexample, with the left-out hypothesis's witness.
/--
info: specimen-verdict: {"aborted":0,"counterexample":{"l":"[0]","x":"1"},"dropped":[{"name":"hall","status":"false","witness":"y := 0"}],
-/
#guard_msgs (info, drop error, drop warning, substring := true) in
set_option specimen.verdict true in
example (l : List Nat) (x : Nat) (hall : ∀ y, y ∈ l → x ≤ y) (h : Sorted l) : Sorted (x :: l) := by
  specimen
  sorry

/-- info: specimen-verdict: {"verdict":"unschedulable"} -/
#guard_msgs (info, drop error, substring := true) in
set_option specimen.verdict true in
specimen_test (∀ n : Nat, n = n → ∃ m, m = n)

-- A result datatype need not occur in the quantified variables' types.
inductive ResultOnly where
  | out : Nat → ResultOnly

def wrapResult (n : Nat) : ResultOnly := .out n

/-- info: 10 tests passed -/
#guard_msgs (info, drop warning, substring := true) in
set_option specimen.emitBasalt true in
specimen_test (min := 1, max := 4, tests := 10) (∀ n : Nat, wrapResult n = wrapResult n)

/-- error: Found counter-example! -/
#guard_msgs (error, drop info, drop warning, substring := true) in
set_option specimen.emitBasalt true in
specimen_test (min := 1, max := 4, tests := 10) (∀ n : Nat, wrapResult n = wrapResult (n + 1))

end TacticBasaltTest
