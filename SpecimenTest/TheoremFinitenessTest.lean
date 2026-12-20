import Specimen
import Specimen.Basalt

/-!
`specimen_test` chooses schedules again once it knows which modes are infinite, as `derive_mutual`
does. Here `write` should take one of the values owed and find what it reads, not guess a value and
check that it is owed, which almost never succeeds.
-/

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.testSeed 1

namespace TheoremFiniteness

inductive Ev where
  | prepare (n : Nat)
  | propose
  | deliver (n : Nat)
  deriving Repr, DecidableEq

inductive Reads : Ev → List Ev → Prop where
  | prepare (n : Nat) : Reads (.prepare n) []
  | propose : Reads .propose [.prepare 1, .prepare 2]
  | deliver (n : Nat) : Reads (.deliver n) [.propose]

inductive Take : List Ev → Ev → List Ev → Prop where
  | here (m : Ev) (ms : List Ev) : Take (m :: ms) m ms
  | there (x m : Ev) (ms rest : List Ev) : Take ms m rest → Take (x :: ms) m (x :: rest)

inductive Explains : List Ev → List Ev → Prop where
  | done : Explains [] []
  | write (owed rest new ms : List Ev) (m : Ev) :
      Take owed m rest → Reads m new → Explains (new ++ rest) ms → Explains owed (m :: ms)

inductive History : List Ev → Prop where
  | start (ms : List Ev) : Explains [.deliver 7] ms → History ms

/--
error: Found counter-example!
-/
#guard_msgs (error, substring := true) in
specimen_test (min := 12, max := 12, tests := 200) (∀ ms : List Ev, History ms → ms.length = 0)

end TheoremFiniteness
