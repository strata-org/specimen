import Specimen
import Specimen.Basalt

/-!
# The totality preference changes the schedule a checker gets

`InSingle x` has to find a list `l` with `EndsIn x l` and `Single l`, and can search either relation and
check the other. Infinitely many lists end in `x`, and only three are single, so only a search of `Single`
admits a total worker. Without `specimen.emitTotal` the scorer prefers `EndsIn`, since `Single` invents
its output (it draws the color unconstrained); with it, `unbounded` ranks first and `Single` is searched.
-/

open Basalt

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace TotalPreferenceTest

inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr

deriving instance Basalt.ArbitrarySized for Color

inductive EndsIn : Color → List Color → Prop where
  | here (x : Color) : EndsIn x [x]
  | up (x : Color) (l : List Color) : EndsIn x l → EndsIn x (.red :: l)

inductive Single : List Color → Prop where
  | mk (c : Color) : Single [c]

inductive InSingle : Color → Prop where
  | mk (x : Color) (l : List Color) : EndsIn x l → Single l → InSingle x

open Lean Elab Command Schedules in
/-- The relations the schedule of `InSingle`'s checker searches, with `specimen.emitTotal` set to `total`. -/
def searched (total : Bool) : CommandElabM (List Name) := do
  let key : SpecKey := { inductiveName := ``InSingle, outputIndices := [], deriveSort := .Checker }
  let memo ← IO.mkRef ({} : Std.HashMap SpecKey MemoEntry)
  withScope (fun sc => { sc with opts := specimen.emitTotal.set sc.opts total }) do
    liftTermElabM do discard <| deriveBestInductiveSchedule key memo
  let some (.done s) := (← memo.get)[key]? | throwError "no schedule for the checker"
  return (s.baseSchedules ++ s.recSchedules).flatMap fun (_, (steps, _)) => steps.filterMap fun
    | .SuchThat _ (.NonRec (rel, _)) _ => some rel
    | _ => none

/-- info: ([`TotalPreferenceTest.EndsIn], [`TotalPreferenceTest.Single]) -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM _ from return (← searched false, ← searched true)

set_option specimen.emitTotal true in
#guard_msgs (warning, error, drop info) in
derive_mutual checker (fun x => InSingle x)

-- The total worker exists: `Decidable` has no other instance here.
#guard decide (InSingle .red) && decide (InSingle .blue)

end TotalPreferenceTest
