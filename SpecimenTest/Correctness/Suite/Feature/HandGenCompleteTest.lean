import SpecimenTest.Correctness.Suite.Prelude

set_option specimen.emitBasalt true
set_option specimen.emitSound false
set_option maxHeartbeats 4000000
set_option specimen.emitComplete true
set_option specimen.completeAllSorts true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.matchTrees true
set_option specimen.richOutput false

/-!
# A derived generator that draws from a hand-written generator of a Boolean test is complete

`IdentIf`'s `parsed` rule draws from a hand-written generator of `isEven n = true`, which has a
completeness instance; the derived generator's completeness reads it.
-/

namespace HandGenComplete
open Specimen.Correctness

def isEven (n : Nat) : Bool := n % 2 == 0

instance : BacktrackGenFor Nat (fun n => isEven n = true) where
  gen _ l := do
    let k : Nat ← Basalt.ArbitrarySized.arbitrarySized l
    return 2 * k

instance : BacktrackGenForComplete Nat (fun n => isEven n = true) where
  complete n h := ⟨ArbitrarySizedComplete.bound (n / 2), fun _ _ _ hl => by
    show Produces (do let k : Nat ← Basalt.ArbitrarySized.arbitrarySized _; return 2 * k : SGen Nat) n
    refine produces_bind_of (ArbitrarySizedComplete.produces (x := n / 2) hl) (produces_pure_iff.mpr ?_)
    simp [isEven] at h; omega⟩

inductive Mode | parsed | any deriving Repr, DecidableEq, Inhabited
deriving instance Basalt.ArbitrarySized for Mode

inductive IdentIf : Mode → Nat → Prop where
  | parsed (n : Nat) : isEven n = true → IdentIf .parsed n
  | any (n : Nat) : IdentIf .any n

inductive IdentsIf : Mode → List Nat → Prop where
  | nil (b : Mode) : IdentsIf b []
  | cons (b : Mode) (n : Nat) (ns : List Nat) : IdentIf b n → IdentsIf b ns → IdentsIf b (n :: ns)

derive_mutual generator (fun b => ∃ ns, IdentsIf b ns)
end HandGenComplete

open HandGenComplete in
#specimen_audit "HandGenComplete"
