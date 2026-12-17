import Specimen
import Specimen.Basalt

/-!
# Each derivation starts from empty caches

`weightFoldCache` keys a weight's fold by its syntax, not by the definitions it unfolds, which can change
between elaborations of a command (the language server re-elaborates). Every elaborator that derives clears
it first (`resetDerivationCaches`). A stale entry would give a later derive the weight of an older
definition, silently. Each entry point is checked: a marker put into the cache must be gone afterwards.

The last test derives a mutual block with `specimen.parallelCodegen`, whose tasks each mint fresh
hygienic names.
-/

open Lean Plausible Specimen Schedules

namespace DerivationCachesTest

inductive Even : Nat → Prop where
  | zero : Even 0
  | succ_succ : Even n → Even n.succ.succ

inductive Odd : Nat → Prop where
  | one : Odd 1
  | succ_succ : Odd n → Odd n.succ.succ

def plant : IO Unit := weightFoldCache.modify (·.insert "marker" (⟨Syntax.missing⟩, true))
def planted : IO Bool := return (← weightFoldCache.get).contains "marker"

#eval plant
#guard_msgs(drop info, drop warning) in
derive_mutual (∃ n, Even n)
/-- info: false -/
#guard_msgs in #eval planted

#eval plant
#guard_msgs(drop info, drop warning) in
derive_generator (∃ n, Odd n)
/-- info: false -/
#guard_msgs in #eval planted

#eval plant
#guard_msgs(drop info, drop warning) in
derive_enumerator (∃ n, Odd n)
/-- info: false -/
#guard_msgs in #eval planted

#eval plant
#guard_msgs (drop info, drop warning) in
example : ∀ n : Nat, Even n → Even (n + 2) := by
  specimen
  sorry
/-- info: false -/
#guard_msgs in #eval planted

/-! ## Parallel code generation -/

set_option specimen.parallelCodegen true in
#guard_msgs (drop info, drop warning) in
derive_mutual (∃ n, Odd n), (∃ n, Even n)

end DerivationCachesTest
