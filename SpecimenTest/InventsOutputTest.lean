import Specimen.Scoring

open Lean Elab Command Schedules Specimen

namespace SpecimenTest.InventsOutput

-- A pair of modes whose chosen schedules can take an output from one another.
mutual
  inductive Left : Nat → Prop where
    | fromRight : Right n → Left n
    | any : Left n

  inductive Right : Nat → Prop where
    | fromLeft : Left n → Right n
end

private def enumKey (rel : Name) : SpecKey :=
  { inductiveName := rel, outputIndices := [0], deriveSort := .Enumerator }

private def takeOutput (rel : Name) : ScheduleStep :=
  .SuchThat [(`n, none)] (.NonRec (rel, [.Unknown `n])) .Enumerator

private def mode (key : SpecKey) (rules : List (Name × List ScheduleStep)) : MemoEntry :=
  .done {
    key
    argNames := [`n]
    recFnName := `aux
    baseSchedules := []
    recSchedules := rules.map fun (ctor, steps) =>
      (ctor, (steps, .ProducerSchedule .Enumerator [.Unknown `n]))
    score := default
  }

run_cmd liftTermElabM do
  let left := enumKey ``Left
  let right := enumKey ``Right
  let cycle := [(``Left.fromRight, [takeOutput ``Right])]
  let rightRules := [(``Right.fromLeft, [takeOutput ``Left])]
  let unseeded := Std.HashMap.ofList [(left, mode left cycle), (right, mode right rightRules)]
  unless (← solveInventsOutput unseeded).isEmpty do
    throwError "a cycle without an unconstrained output invented a value"

  let seeded := cycle ++ [(``Left.any, [.Unconstrained `n (.NonRec (``Nat, [])) .Enumerator])]
  let entries := [(left, mode left seeded), (right, mode right rightRules)]
  for ordered in [entries, entries.reverse] do
    let m := Std.HashMap.ofList ordered
    let solved ← solveInventsOutput m
    unless solved.size == 2 && solved.contains left && solved.contains right do
      throwError "an unconstrained output did not propagate around the cycle"
    let memo ← IO.mkRef m
    for key in solved.toList do inventsOutput.store memo key ⟨true⟩
    let caller : SpecKey := { inductiveName := ``Nat.le, outputIndices := [], deriveSort := .Checker }
    let score ← Scoring.budgetAwareStepScorer caller (← memo.get) {} (takeOutput ``Right)
    unless score.fabrication == 1 do
      throwError "the checker did not score the recursively invented output as fabrication"

end SpecimenTest.InventsOutput
