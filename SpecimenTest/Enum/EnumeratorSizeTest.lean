import Specimen.DecOpt
import Specimen.Enumerators
import Specimen.DeriveConstrainedProducer
import Specimen.EnumeratorCombinators
import Specimen.DeriveChecker

/-! Tests for enumerator fuel/size behavior across `DecOpt` and constrained enumerators. -/

-- The test reads the `EnumSizedSuchThat` instance, which is derived with Basalt emission off.
set_option specimen.emitBasalt false

inductive onetrue : Nat → Prop where
| bad1 : False → onetrue n
| bad2 : False → onetrue n
| good : onetrue (Nat.succ Nat.zero)

inductive onetrue' : Nat → Prop where
| bad : False → onetrue' n
| good : onetrue' (Nat.succ Nat.zero)

/-

Ensures that the subenumerator derived from each constructor is used exactly once when
combining them into the top level enumerator for an inductive family.

-/

#guard_msgs(warning, drop info) in
derive_enumerator ∃ (n : _), onetrue n
#guard_msgs(warning, drop info) in
derive_enumerator ∃ (n : _), onetrue' n

/--
info: 1
-/
#guard_msgs(info) in
#eval (LazyList.toList (runSizedEnumOk (EnumSizedSuchThat.enumSizedST (fun t => onetrue t)) 5)).length

/--
info: 1
-/
#guard_msgs(all) in
#eval (LazyList.toList (runSizedEnumOk (EnumSizedSuchThat.enumSizedST (fun t => onetrue' t)) 5)).length
