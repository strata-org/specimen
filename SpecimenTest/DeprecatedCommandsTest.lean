import Specimen
import Specimen.Basalt

/-!
# The single-relation commands are `derive_mutual`, and say so

`derive_generator`, `derive_generator_multi`, `derive_enumerator` and `derive_checker` are `derive_mutual`
of one entry: they derive the dependencies, emit what `specimen.emitBasalt` selects, and use every default.
Each warns that it is deprecated, unless `specimen.warnDeprecated` is off.
-/

open Plausible

set_option specimen.warnDeprecated true

namespace DeprecatedCommandsTest

inductive Even : Nat → Prop where
  | zero : Even 0
  | succ_succ : Even n → Even n.succ.succ

/-- warning: `derive_generator` is deprecated: it is now `derive_mutual generator (…)`, which also derives its dependencies -/
#guard_msgs(warning, drop info, whitespace := lax) in
derive_generator (∃ n, Even n)

/-- warning: `derive_checker` is deprecated: it is now `derive_mutual checker (…)` -/
#guard_msgs(warning, drop info, whitespace := lax) in
derive_checker (fun n => Even n)

inductive Odd : Nat → Prop where
  | one : Odd 1
  | succ_succ : Odd n → Odd n.succ.succ

/-- warning: `derive_enumerator` is deprecated: it is now `derive_mutual enumerator (…)` -/
#guard_msgs(warning, drop info, whitespace := lax) in
derive_enumerator (∃ n, Odd n)

-- with the option off the command is silent
set_option specimen.warnDeprecated false in
#guard_msgs(warning, drop info) in
derive_generator (∃ n, Odd n)

end DeprecatedCommandsTest
