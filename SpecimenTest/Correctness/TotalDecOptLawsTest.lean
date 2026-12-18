import Specimen
import Specimen.Basalt
import Specimen.Correctness.LawClasses
import Specimen.Correctness.CheckHyps

/-!
# The laws of a total checker's `DecOpt`

Under `specimen.preferTotal` a checker with a total worker has a `DecOpt` instance that runs it
(`DecOpt.ofTotal`). Its laws are `W.dec_iff`'s, read through that instance, and hold of the instance whatever
the checker is:

* soundness, `.ok true` means the relation holds, and the refutation, `.ok false` means it does not
  (`DecOpt.ofTotal_ok_true`, `DecOpt.ofTotal_ok_false`, which `check_hyps` reads a check by);
* completeness at every size, with no bound to choose (`DecOptCompleteAll`, `DecOptRefuteCompleteAll`,
  which the completeness proofs read a check by), and so the bounded classes (`DecOptComplete`,
  `DecOptRefuteComplete`).
-/

open Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.emitTotal true
set_option specimen.preferTotal true

namespace TotalDecOptLawsTest

inductive Sorted : List Nat → Prop where
  | nil : Sorted []
  | one (x : Nat) : Sorted [x]
  | cons (x y : Nat) (rest : List Nat) : x ≤ y → Sorted (y :: rest) → Sorted (x :: y :: rest)

derive_mutual checker (fun l => Sorted l)

-- soundness, whatever the size
example (l : List Nat) (n : Nat) (h : DecOpt.decOpt (Sorted l) n = .ok true) : Sorted l :=
  DecOpt.ofTotal_ok_true h
-- and the refutation
example (l : List Nat) (n : Nat) (h : DecOpt.decOpt (Sorted l) n = .ok false) : ¬ Sorted l :=
  DecOpt.ofTotal_ok_false h

-- completeness at every size, with no bound
example (l : List Nat) (h : Sorted l) (n : Nat) : DecOpt.decOpt (Sorted l) n = .ok true :=
  DecOptCompleteAll.ok h n
example (l : List Nat) (h : ¬ Sorted l) (n : Nat) : DecOpt.decOpt (Sorted l) n = .ok false :=
  DecOptRefuteCompleteAll.ok h n

-- the bounded classes follow, with the bound `0`
example (l : List Nat) : DecOptComplete (Sorted l) := inferInstance
example (l : List Nat) : DecOptRefuteComplete (Sorted l) := inferInstance

-- a checker's total verdict is decidable by itself: the check decides the premise
example (l : List Nat) : Decidable (Sorted l) := decidableOfDecOptAll (Sorted l)

end TotalDecOptLawsTest
