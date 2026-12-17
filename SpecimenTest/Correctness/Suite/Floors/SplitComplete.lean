import SpecimenTest.Correctness.Suite.Prelude

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.emitComplete true
set_option specimen.completeAllSorts true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.richOutput false
set_option specimen.plainBinds true
set_option specimen.matchTrees true
set_option specimen.parallelProofs true
set_option specimen.parallelCodegen true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

/-!
# A generator whose size is split among its calls is complete

`Dead`'s rules take two or three operands, each drawn with its part of a split of the size. The
generator is complete: every derivation is drawn at a large enough size, some split giving each
operand enough.
-/

namespace SplitComplete
inductive Ex where
  | lit (n : Nat) | var | bin (a b : Ex) | ite (c t e : Ex) | list (xs : List Ex)
  deriving Repr, Inhabited

mutual
inductive Dead : Nat → Ex → Prop where
  | lit (k n : Nat) : Dead k (.lit n)
  | var (k : Nat) : Dead k .var
  | bin (k : Nat) (a b : Ex) : Dead k a → Dead k b → Dead k (.bin a b)
  | ite (k : Nat) (c t e : Ex) : Dead k c → Dead k t → Dead k e → Dead k (.ite c t e)
  | list (k : Nat) (xs : List Ex) : DeadList k xs → Dead k (.list xs)
inductive DeadList : Nat → List Ex → Prop where
  | nil (k : Nat) : DeadList k []
  | cons (k : Nat) (x : Ex) (xs : List Ex) : Dead k x → DeadList k xs → DeadList k (x :: xs)
end

derive_mutual
  generator (fun k => ∃ x, Dead k x),
  checker (fun k x => Dead k x)
end SplitComplete

open SplitComplete in
#specimen_audit "SplitComplete"
