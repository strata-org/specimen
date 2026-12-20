import Specimen
import Specimen.Basalt

/-!
# `specimen.emitSound` needs what it proves things about

The laws `specimen.emitSound` asks for are about the Basalt reading of the derived code, and the derivation
that emits them is the one `specimen.autoDeriveDeps` selects. Without either, nothing is proved and, before
this check, nothing was said. Each is an error now.
-/

open Plausible

namespace EmitSoundFlagsTest

inductive Even : Nat → Prop where
  | zero : Even 0
  | succ_succ : Even n → Even n.succ.succ

set_option specimen.emitSound true
set_option specimen.emitBasalt false

/-- error: specimen.emitSound has no effect without specimen.emitBasalt: the laws are about the Basalt reading of the derived code. Set specimen.emitBasalt, or turn specimen.emitSound off. -/
#guard_msgs(error, drop info, whitespace := lax) in
derive_mutual (∃ n, Even n)

set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps false

/-- error: specimen.emitSound has no effect without specimen.autoDeriveDeps: the derivation without it emits no laws. Set specimen.autoDeriveDeps, or turn specimen.emitSound off. -/
#guard_msgs(error, drop info, whitespace := lax) in
derive_mutual (∃ n, Even n)

end EmitSoundFlagsTest
