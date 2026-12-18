import SpecimenTest.Correctness.DeferSound.Replay

/-! A second replay, in a file that imports one that replayed already, declares nothing: it used to fail with
`already declared`. -/

open Lean Elab Command

#specimen_sound_replay

#eval show CommandElabM Unit from do
  let env ← getEnv
  unless ((Specimen.derivedWorkers env).filter fun (w, _) => env.contains (w ++ `sound)).size == 1 do
    throwError "the second replay changed the laws"
