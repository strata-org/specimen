import Specimen
import Specimen.Basalt
import Specimen.Interp.FromCompiled

/-!
# A checker scored before a cycle settled is scored again

`One` and `Other` are in a cycle and both invent their output: `One` draws a color, and `Other` takes its
output from `One`. `Other` is derived while `One` is in progress, so it is first taken not to invent, and
`Find`'s checker, scored then, would search it. `settleModes` finds the right value and scores the checker
again, which then searches `Grow`. `derive_mutual` and `deriveChoice` both have to do this, without
`specimen.emitTotal` too.
-/

open Basalt Lean Elab Command Schedules

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false
set_option specimen.emitTotal false

namespace SettleModesTest

inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr

deriving instance Basalt.ArbitrarySized for Color

/-- Searched without inventing anything. -/
inductive Grow : List Color → Prop where
  | nil : Grow []
  | cons (l : List Color) : Grow l → Grow (.red :: l)

mutual
inductive One : List Color → Prop where
  | mk (c : Color) : One [c]
  | other (l : List Color) : Other l → One l
inductive Other : List Color → Prop where
  | one (l : List Color) : One l → Other l
end

inductive Find : Color → Prop where
  | mk (x : Color) (l : List Color) (u : List Color) : One u → Other l → Grow l → Find x

/-- The relations `Find`'s checker searches, by the schedules in `memo`. -/
def searched (memo : Std.HashMap SpecKey MemoEntry) : CommandElabM (List Name) := do
  let some (.done s) := memo[({ inductiveName := ``Find, outputIndices := [], deriveSort := .Checker } : SpecKey)]?
    | throwError "no schedule for the checker"
  return (s.baseSchedules ++ s.recSchedules).flatMap fun (_, (steps, _)) => steps.filterMap fun
    | .SuchThat _ (.NonRec (rel, _)) _ => some rel
    | _ => none

def one : SpecKey := { inductiveName := ``One, outputIndices := [0], deriveSort := .Enumerator }
def find : SpecKey := { inductiveName := ``Find, outputIndices := [], deriveSort := .Checker }

-- The schedule of the search alone, and the settled one.
/-- info: ([`SettleModesTest.One, `SettleModesTest.Other], [`SettleModesTest.One, `SettleModesTest.Grow]) -/
#guard_msgs (whitespace := lax) in
#eval show CommandElabM (List Name × List Name) from do
  resetDerivationCaches
  let memo ← IO.mkRef ({} : Std.HashMap SpecKey MemoEntry)
  for k in [one, find] do liftTermElabM do discard <| deriveBestInductiveSchedule k memo
  let before ← searched (← memo.get)
  settleModes memo [one, find]
  return (before, ← searched (← memo.get))

/-- info: [`SettleModesTest.One, `SettleModesTest.Grow] -/
#guard_msgs in
#eval show CommandElabM (List Name) from return ← searched (← Specimen.Interp.deriveChoice find).memo

#guard_msgs (warning, error, drop info) in
derive_mutual enumerator (∃ l, One l), checker (fun x => Find x)

-- `derive_mutual` settles too: the checker it emits searches `Grow`, so `Grow` has an enumerator.
run_cmd do
  unless (Specimen.derivedWorkers (← getEnv)).any fun (_, w) => w.rel == ``Grow && w.sort == .Enumerator do
    throwError "`derive_mutual` did not score the checker again: nothing enumerates `Grow`"

end SettleModesTest
