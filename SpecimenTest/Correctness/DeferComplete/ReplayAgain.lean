import SpecimenTest.Correctness.DeferComplete.Replay

/-! Everything, in a file that imports one that proved a part: only the rest is declared. -/

open Lean Elab Command

#specimen_prove_all_but []

#eval show CommandElabM Unit from do
  unless (← provedComplete `complete) == 2 && (← provedComplete `instComplete) == 2 do
    throwError "the second replay did not prove what the first left"
