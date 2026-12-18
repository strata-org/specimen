import SpecimenTest.Correctness.DeferSound.TotalCheckDerive

/-! The deferred proofs, run: the generator has its law, and it is proved through the law of the total
checker's `DecOpt` instance (`W.dec_iff`, through its `Decidable` instance), not the fuelled checker's. -/

open Lean Elab Command

#specimen_sound_replay

/-- The constants a theorem uses, and those of this module's own it uses in turn. -/
def usedConstants (env : Environment) (c : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [c]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      -- only what this module declares is followed: the rest is imported
      if (env.getModuleIdxFor? n).isNone then
        if let some ci := env.find? n then
          todo := ci.getUsedConstantsAsSet.toList ++ todo
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let gens := (Specimen.derivedWorkers env).filter fun (w, i) =>
    i.sort == .Generator && i.rel == ``TotalCheckDeferTest.Both && env.contains (w ++ `sound)
  unless gens.size == 1 do throwError "expected one proved generator of Both, got {gens.size}"
  let used := usedConstants env (gens[0]!.1 ++ `sound)
  -- the check `IsEven a`, a direct call of the total checker (`DecOpt.decOpt` at `instDecOptOfDecidable`, no
  -- fuel), is read as `decide (IsEven a) = true`, at the `Decidable` instance `decidable_of_iff _ W.dec_iff`
  unless used.contains ``decide_eq_true_eq do
    throwError "the generator's soundness does not read its check as a decided proposition"
  unless used.toList.any fun n => (env.find? n).any fun ci => ci.getUsedConstantsAsSet.toList.any (·.getString! == "dec_iff") do
    throwError "the generator's soundness does not read its check by the total checker's law"
  -- and not by the fuelled checker's
  if used.toList.any fun n => n.getString! == "checkSound" then
    throwError "the generator's soundness uses a fuelled checker's law"
