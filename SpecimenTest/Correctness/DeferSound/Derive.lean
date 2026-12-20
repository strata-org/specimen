import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf

/-!
# `specimen.deferSound`, across files

`Derive` derives a generator with its proofs deferred: the workers are declared and the proofs' steps are
recorded. `Replay` imports it and replays them; `ReplayAgain` imports `Replay` and replays them again, which
must declare nothing (the step is recorded in the environment `ReplayAgain` sees, and its theorems are there).
-/

namespace DeferSoundTest

inductive Ev : Nat → Prop where
  | z : Ev 0
  | ss : ∀ n, Ev n → Ev (n + 2)

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.deferSound true
set_option specimen.richOutput false

derive_mutual generator (∃ n, Ev n)

end DeferSoundTest
