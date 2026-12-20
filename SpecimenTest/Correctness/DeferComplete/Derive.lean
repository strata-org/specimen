import Specimen
import Specimen.Basalt
import Specimen.Correctness.CompleteOf
import Specimen.Correctness.EnumSoundOf

/-!
# `specimen.deferComplete`, across files

`Derive` derives a generator and an enumerator with their completeness deferred. `Replay` proves one
component and leaves the other out; `ReplayAgain` imports it and proves everything, which must declare only
what `Replay` left; `ReplayThird` imports that and repeats each command, which must declare nothing.
-/

namespace DeferCompleteTest

inductive Ev : Nat → Prop where
  | z : Ev 0
  | ss : ∀ n, Ev n → Ev (n + 2)

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.emitComplete true
set_option specimen.completeAllSorts true
set_option specimen.deferComplete true
set_option specimen.richOutput false

derive_mutual generator (∃ n, Ev n)
derive_mutual enumerator (∃ n, Ev n)

end DeferCompleteTest
