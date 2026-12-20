import Specimen.KeyDomain
import Specimen.Correctness.SoundOf

namespace Specimen.Correctness

/-- A narrowed key draw only returns keys of its range, whatever the cuts. -/
@[specimen_sound] theorem key_draw_sound {K : Type} [Keys K] (P : K → Prop) [KeyRange P]
    (cs : List Cut) :
    succObs.spec (Specimen.drawKey P (G := SGen) cs) (fun k => P k) := by
  unfold Specimen.drawKey
  dsimp
  split
  · walk
    rename_i hlt i hi
    exact drawKey_mem P cs i hlt (by omega)
  · walk

end Specimen.Correctness
