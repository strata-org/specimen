import Specimen
import Specimen.Basalt
import Specimen.Correctness.CheckSoundOf
import Specimen.Correctness.EnumSoundOf

/-! A derived checker with a negated decidable premise, and a generator that checks it. -/

namespace Specimen.Correctness.CheckNegTest
open Basalt Specimen.Correctness

inductive Neq : Nat → Nat → Prop where
  | mk : ∀ a b, ¬ (a = b) → Neq a b

inductive Use : Nat → Nat → Bool → Prop where
  | mk : ∀ a b, Neq a b → Use a b true

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.emitSound true

derive_mutual generator (fun a b => ∃ t, Use a b t)

-- Every worker this file derived has its soundness laws.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ws := (Specimen.derivedWorkers env).filter fun (w, _) => env.getModuleIdxFor? w |>.isNone
  if ws.isEmpty then throwError "no derived workers"
  for (w, i) in ws do
    let laws := match i.sort with
      | .Generator => [`sound] | .Enumerator => [`sound, `searchSound] | .Checker => [`checkSound]
      | .Theorem => []
    for l in laws do
      unless env.contains (w ++ l) do throwError "{w} has no {l}"
end Specimen.Correctness.CheckNegTest
