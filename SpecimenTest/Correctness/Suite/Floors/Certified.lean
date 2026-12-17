import Specimen
import Specimen.Basalt
import Specimen.Correctness.SoundOf
import Specimen.Correctness.FloorOf
set_option specimen.emitBasalt true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.emitSound true

/-!
# Certified floors: rules with calls on inputs not smaller left out

`HT`'s `add`, `eq` and `fst` call `HT` at inputs not smaller than their own. Each is left out of the
floor with a certificate (`floor_cert`), so the floor is exact. `HT2`'s `deref` is a real shortcut, its
certificate fails, and the floor falls back to counting the call as `0`, which is exact there too.
-/
namespace FT
inductive Ty where
  | int | bool | set (t : Ty) | pair (a b : Ty)
  deriving Repr, DecidableEq, Inhabited
inductive E where
  | lit (n : Nat) | tt | ff | add (a b : E) | eq (a b : E) | single (x : E) | mkPair (a b : E) | fst (e : E)
  deriving Repr, Inhabited
inductive HT : E → Ty → Prop where
  | lit (n : Nat) : HT (.lit n) .int
  | tt : HT .tt .bool
  | ff : HT .ff .bool
  | add (a b : E) : HT a .int → HT b .int → HT (.add a b) .int
  | eq (a b : E) : HT a .int → HT b .int → HT (.eq a b) .bool
  | single (x : E) (t : Ty) : HT x t → HT (.single x) (.set t)
  | pair (a b : E) (ta tb : Ty) : HT a ta → HT b tb → HT (.mkPair a b) (.pair ta tb)
  | fst (e : E) (ta tb : Ty) : HT e (.pair ta tb) → HT (.fst e) ta
deriving instance Basalt.ArbitrarySized for Ty
derive_mutual generator (fun t => ∃ e, HT e t)
/-- a lookup, as Cedar's map relations -/
inductive Look : Nat → Nat → List (Nat × Nat) → Prop where
  | here (k v : Nat) (r : List (Nat × Nat)) : Look k v ((k, v) :: r)
  | there (k v k' v' : Nat) (r : List (Nat × Nat)) : k ≠ k' → Look k v r → Look k v ((k', v') :: r)
derive_mutual generator (fun k m => ∃ v, Look k v m)
/-- a shortcut: a reference of any type is a literal, and dereferencing it gives that type -/
inductive Ty2 where
  | int | set (t : Ty2) | ref (t : Ty2)
  deriving Repr, DecidableEq, Inhabited
deriving instance Basalt.ArbitrarySized for Ty2
inductive E2 where
  | lit | mkref | single (x : E2) | deref (e : E2)
  deriving Repr, Inhabited
inductive HT2 : E2 → Ty2 → Prop where
  | lit : HT2 .lit .int
  | mkref (t : Ty2) : HT2 .mkref (.ref t)
  | single (x : E2) (t : Ty2) : HT2 x t → HT2 (.single x) (.set t)
  | deref (e : E2) (t : Ty2) : HT2 e (.ref t) → HT2 (.deref e) t
derive_mutual generator (fun t => ∃ e, HT2 e t)
end FT

open FT
-- exact: the least sizes the generator succeeds at
#guard specimen_gen_FT_HT_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floor (.set (.set .int)) == 2
#guard specimen_gen_FT_HT_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floor (.set (.set (.set .int))) == 3
#guard specimen_gen_FT_HT_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floor (.pair (.pair .int .int) (.set (.set .int))) == 4
-- and a draw bears it out: no draw succeeds one size below the floor, some succeed at it
open Plausible in
/-- info: [(2, 0, true), (3, 0, true), (4, 0, true)] -/
#guard_msgs in
#eval show IO _ from do
  let hits (t : Ty) (size : Nat) : IO Nat := do
    let xs ← Gen.sampleWithSeed 40 (fun _ => ArbitrarySizedSuchThat.arbitrarySizedST (fun e => HT e t) size) 5 11
    return (xs.filterMap id).size
  let cases : List (Ty × Nat) := [(.set (.set .int), 2), (.set (.set (.set .int)), 3),
    (.pair (.pair .int .int) (.set (.set .int)), 4)]
  cases.mapM fun (t, f) => do return (f, ← hits t (f - 1), decide ((← hits t f) > 0))
-- the shortcut: falls back
#guard specimen_gen_FT_HT2_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floor (.set (.set (.set .int))) == 1
/-- info: 'FT.specimen_gen_FT_HT_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms specimen_gen_FT_HT_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floorSound
/-- info: 'FT.specimen_gen_FT_HT2_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floorSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms specimen_gen_FT_HT2_0__SpecimenTest_Correctness_Suite_Floors_Certified_FT.floorSound
