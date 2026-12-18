import SpecimenTest.Correctness.DeferSound.Derive

/-! The deferred proofs, run: after `#specimen_sound_replay` the generator has its law, and before it does
not. -/

open Lean Elab Command

/-- The derived workers that have a `sound` theorem. -/
def provedWorkers : CommandElabM Nat := do
  let env ← getEnv
  return ((Specimen.derivedWorkers env).filter fun (w, _) => env.contains (w ++ `sound)).size

#eval show CommandElabM Unit from do
  unless (← provedWorkers) == 0 do throwError "a deferred proof was run before the replay"

#specimen_sound_replay

#eval show CommandElabM Unit from do
  unless (← provedWorkers) == 1 do throwError "the replay did not prove the derived generator"
