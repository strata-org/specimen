import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf

/-!
# A soundness law asked for and not proved

`Bare` has a hand-written generator with no `@[specimen_sound]` law, so the proof of the soundness of a
generator that draws from it has nothing to close the premise with. By default that fails the
derivation; under `specimen.warnUnprovedLaws` the report that the law is missing is a warning, and the
worker is declared either way.
-/

namespace EmitSoundUnprovedTest

open Basalt Specimen.Correctness

inductive Bare : Nat → Prop where
  | mk : ∀ n, 10 ≤ n → Bare n

/-- No law: the generator is correct, but nothing says so. -/
instance : BacktrackGenFor Nat (fun n => Bare n) where
  gen s _ := do
    let k ← chooseNat 0 s
    pure (10 + k)

inductive User : Nat → Prop where
  | mk : ∀ n, Bare n → User n

inductive UserW : Nat → Prop where
  | mk : ∀ n, Bare n → UserW n

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.richOutput false

/--
error: ctor_leaf: no constructor of EmitSoundUnprovedTest.User closes
f✝ : ℕ
ih✝ :
  ∀ (initSize size : ℕ),
    succObs.spec
      (specimen_gen_EmitSoundUnprovedTest_User_0__SpecimenTest_Correctness_EmitSoundUnprovedTest_EmitSoundUnprovedTest
        f✝ initSize size)
      fun v => User v
initSize✝ size✝ a✝ : ℕ
⊢ User a✝
---
error: specimen.emitSound: EmitSoundUnprovedTest.specimen_gen_EmitSoundUnprovedTest_User_0__SpecimenTest_Correctness_EmitSoundUnprovedTest_EmitSoundUnprovedTest not proved sound: the proof did not close: a leaf was admitted
-/
#guard_msgs (error, drop info, whitespace := lax) in
derive_mutual generator (∃ n, User n)

set_option specimen.warnUnprovedLaws true

-- The leaf the proof could not close still logs its own error (`all_goals` does, before the proof is
-- found to have a `sorry`); only the law's report is a warning.
/--
error: ctor_leaf: no constructor of EmitSoundUnprovedTest.UserW closes
f✝ : ℕ
ih✝ :
  ∀ (initSize size : ℕ),
    succObs.spec
      (specimen_gen_EmitSoundUnprovedTest_UserW_0__SpecimenTest_Correctness_EmitSoundUnprovedTest_EmitSoundUnprovedTest
        f✝ initSize size)
      fun v => UserW v
initSize✝ size✝ a✝ : ℕ
⊢ UserW a✝
---
warning: specimen.emitSound: EmitSoundUnprovedTest.specimen_gen_EmitSoundUnprovedTest_UserW_0__SpecimenTest_Correctness_EmitSoundUnprovedTest_EmitSoundUnprovedTest not proved sound: the proof did not close: a leaf was admitted
-/
#guard_msgs (error, warning, drop info, whitespace := lax) in
derive_mutual generator (∃ n, UserW n)

end EmitSoundUnprovedTest
