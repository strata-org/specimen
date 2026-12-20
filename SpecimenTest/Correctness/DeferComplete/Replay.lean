import SpecimenTest.Correctness.DeferComplete.Derive

/-! The generator's component proved, and the enumerator's searches; the enumerator's own left out. -/

open Lean Elab Command

/-- The derived workers that have the law `l`. -/
def provedComplete (l : Name) : CommandElabM Nat := do
  let env ← getEnv
  return ((Specimen.derivedWorkers env).filter fun (w, _) => env.contains (w ++ l)).size

#eval show CommandElabM Unit from do
  unless (← provedComplete `complete) == 0 do throwError "a deferred proof was run before the replay"

#specimen_prove_all_but [enum DeferCompleteTest.Ev [0]]

#eval show CommandElabM Unit from do
  unless (← provedComplete `complete) == 1 && (← provedComplete `searchHits) == 1 do
    throwError "expected the generator complete and the enumerator's searches"
