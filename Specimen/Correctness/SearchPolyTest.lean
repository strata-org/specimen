import Specimen
import Specimen.Basalt
import Specimen.Correctness.CheckSoundOf
import Specimen.Correctness.EnumSoundOf

/-! A derived enumerator over a relation with type parameters: its search laws. -/

namespace Specimen.Correctness.SearchPolyTest
open Basalt Specimen.Correctness

inductive MC {α β : Type} : α → β → List (α × β) → Prop where
  | here : ∀ k v rest, MC k v ((k, v) :: rest)
  | there : ∀ k v p rest, MC k v rest → MC k v (p :: rest)

set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.emitSound true

derive_mutual enumerator (fun k l => ∃ v, MC k v l)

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

end Specimen.Correctness.SearchPolyTest
