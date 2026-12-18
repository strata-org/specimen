import SpecimenTest.Correctness.Suite.Prelude
import Specimen.Correctness.Workers

set_option specimen.emitBasalt true
set_option specimen.emitSound true
set_option specimen.emitComplete true
set_option specimen.deferComplete true
set_option specimen.parallelProofs true
set_option specimen.sizeSplit true
set_option specimen.deriveFloors true
set_option specimen.deferSound true
set_option specimen.completeAllSorts true
set_option specimen.richOutput false
set_option specimen.fundep true
set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true
set_option maxHeartbeats 4000000

/-!
# Soundness of a generator whose rules share a call (`specimen.fundep`)

`HT` types an expression in a context and returns a count, threaded through `&&` and `ite`. Its
`and` rules all start with the typing of the left operand, with `Mrg` after it, so under
`specimen.fundep` they share that call and dispatch on its type. The soundness proof must follow the
shared branch.
-/

namespace FdToy2

inductive BT | tt | ff | any deriving DecidableEq, Repr, Inhabited
inductive Ty | bool (b : BT) | int | set (t : Ty) deriving DecidableEq, Repr, Inhabited
inductive Ex | tru | fls | num (n : Nat) | not (e : Ex) | and (a b : Ex) | lt (a b : Ex)
  | ite (c t e : Ex) | or (a b : Ex) | cAll (a b : Ex) | emp
  deriving DecidableEq, Repr, Inhabited

deriving instance Basalt.ArbitrarySized for Ex

inductive NotFf : BT → Prop
  | tt : NotFf .tt
  | any : NotFf .any

/-- `c'` is `c` with `k` more: the context after a left operand. -/
inductive Mrg : Nat → Nat → Nat → Prop
  | mk : ∀ a b, Mrg a b (a + b)

/-- Typing in a context `c` (input) with a count `k` (output), threaded through `&&` and `ite`
    like Cedar's capabilities. -/
def inter (a b : Nat) : Nat := a * b

inductive Lub : Ty → Ty → Ty → Prop
  | refl : ∀ t, Lub t t t

inductive HT : Nat → Ex → Ty → Nat → Prop
  | tru : ∀ c, HT c .tru (.bool .tt) 1
  | fls : ∀ c, HT c .fls (.bool .ff) 1
  | num : ∀ c n, HT c (.num n) .int 1
  | notTt : ∀ c e k, HT c e (.bool .tt) k → HT c (.not e) (.bool .ff) (k + 1)
  | notFf : ∀ c e k, HT c e (.bool .ff) k → HT c (.not e) (.bool .tt) (k + 1)
  | notAny : ∀ c e k, HT c e (.bool .any) k → HT c (.not e) (.bool .any) (k + 1)
  | andFf : ∀ c a b k, HT c a (.bool .ff) k → HT c (.and a b) (.bool .ff) (k + 1)
  | andTtFf : ∀ c c' a b k₁ k₂, HT c a (.bool .tt) k₁ → Mrg c k₁ c' → HT c' b (.bool .ff) k₂ →
      HT c (.and a b) (.bool .ff) (k₁ + k₂)
  | andTtTt : ∀ c c' a b k₁ k₂, HT c a (.bool .tt) k₁ → Mrg c k₁ c' → HT c' b (.bool .tt) k₂ →
      HT c (.and a b) (.bool .tt) (k₁ + k₂)
  | andTtAny : ∀ c c' a b k₁ k₂, HT c a (.bool .tt) k₁ → Mrg c k₁ c' → HT c' b (.bool .any) k₂ →
      HT c (.and a b) (.bool .any) (k₁ + k₂)
  | andAnyFf : ∀ c c' a b k₁ k₂, HT c a (.bool .any) k₁ → Mrg c k₁ c' → HT c' b (.bool .ff) k₂ →
      HT c (.and a b) (.bool .ff) (k₁ + k₂)
  | andAnyTt : ∀ c c' a b k₁ k₂, HT c a (.bool .any) k₁ → Mrg c k₁ c' → HT c' b (.bool .tt) k₂ →
      HT c (.and a b) (.bool .any) (k₁ + k₂)
  | andAnyAny : ∀ c c' a b k₁ k₂, HT c a (.bool .any) k₁ → Mrg c k₁ c' → HT c' b (.bool .any) k₂ →
      HT c (.and a b) (.bool .any) (k₁ + k₂)
  | lt : ∀ c a b k₁ k₂, HT c a .int k₁ → HT c b .int k₂ → HT c (.lt a b) (.bool .any) (k₁ + k₂)
  | iteTt : ∀ c c' x y z ty k₁ k₂, HT c x (.bool .tt) k₁ → Mrg c k₁ c' → HT c' y ty k₂ →
      HT c (.ite x y z) ty (k₁ + k₂)
  | iteFf : ∀ c x y z ty k₁ k₂, HT c x (.bool .ff) k₁ → HT c z ty k₂ → HT c (.ite x y z) ty (k₁ + k₂)
  | cAll : ∀ c a b t₁ t₂ t k₁ k₂, HT c a (.set t₁) k₁ → HT c b (.set t₂) k₂ → Lub t₁ t₂ t → HT c (.cAll a b) (.bool .any) (k₁ + k₂)
  | emp : ∀ c, HT c .emp (.set .int) 0
  | orShort : ∀ c a b k, HT c a (.bool .tt) k → HT c (.or a b) (.bool .tt) 0
  | orFfThen : ∀ c a b bb k₁ k₂, HT c a (.bool .ff) k₁ → HT c b (.bool bb) k₂ → HT c (.or a b) (.bool bb) k₂
  | orAnyTt : ∀ c a b k₁ k₂, HT c a (.bool .any) k₁ → HT c b (.bool .tt) k₂ → HT c (.or a b) (.bool .tt) 0
  | orAnyFf : ∀ c a b k₁ k₂, HT c a (.bool .any) k₁ → HT c b (.bool .ff) k₂ → HT c (.or a b) (.bool .any) k₁
  | orAnyAny : ∀ c a b k₁ k₂, HT c a (.bool .any) k₁ → HT c b (.bool .any) k₂ → HT c (.or a b) (.bool .any) (inter k₁ k₂)
  | iteAny : ∀ c c' x y z ty k₁ k₂ k₃, HT c x (.bool .any) k₁ → Mrg c k₁ c' → HT c' y ty k₂ →
      HT c z ty k₃ → HT c (.ite x y z) ty (k₁ + k₂ + k₃)


@[specimen_fundep] theorem mrg_unique {a b c c' : Nat} : Mrg a b c → Mrg a b c' → c = c' := by
  intro h1 h2; cases h1; cases h2; rfl

@[specimen_fundep] theorem ht_unique {c : Nat} {e : Ex} {t₁ t₂ : Ty} {k₁ k₂ : Nat} :
    HT c e t₁ k₁ → HT c e t₂ k₂ → t₁ = t₂ ∧ k₁ = k₂ := by
  intro h1
  induction h1 generalizing t₂ k₂ <;> intro h2 <;> cases h2 <;> grind [mrg_unique]

derive_mutual
  generator (fun c e ty => ∃ k, HT c e ty k)

#specimen_prove_sound
#specimen_prove_all_but []
#specimen_audit ""

end FdToy2
