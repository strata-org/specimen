import Specimen.BasaltClasses

/-!
# Key domains, key ranges and narrowed draws

A generator often draws a key `x` from a range `[lo, hi)` and then hands intervals around `x` to
child premises: `[lo, x)` and `[x + 1, hi)` for a search tree. When each child is known to need at
least some number of keys, those needs bound `x` before it is drawn. This module states that
reasoning once, for any key type, any number of children and children on either side of `x`.

* `Keys K` embeds the keys into `Int` and can step `n` keys up from a key. Counting and all bound
  arithmetic happen in `Int`, so the laws are plain linear arithmetic.
* `KeyRange P` says a predicate on keys is exactly a range: `P x ↔ lo ≤ x < hi`. It is a class on
  the predicate, so it does not care which argument of a relation the key is.
* `Cut` is one child's requirement pulled back onto `x`. A child interval with an endpoint `x + c`
  that needs `n` keys gives a lower or an upper bound on `x`. Intersecting the range with all cuts
  is exact (`bounds_iff`): it keeps every `x` that every cut allows and nothing else.
* `drawKey` samples uniformly from that intersection, and fails when it is empty.

Soundness of a draw (`drawKey_mem`) needs only `KeyRange`. That the cuts never exclude a valid key
(`Cut.below_holds`, `Cut.above_holds`) needs each child's capacity theorem, which
`derive_key_capacity` proves.
-/

namespace Specimen

/-- Keys with an order embedding into `Int` and a way to step up from a key. `shift a n` need only
be right when the key `n` places above `a` exists, which `shift_toInt` expresses by bounding it with
some key `b`. -/
class Keys (K : Type) where
  toInt : K → Int
  shift : K → Nat → K
  shift_toInt : ∀ (a b : K) (n : Nat), toInt a + n ≤ toInt b → toInt (shift a n) = toInt a + n

namespace Keys

variable {K : Type} [Keys K]

/-- The number of keys in `[a, b)`. -/
def count (a b : K) : Nat := (toInt b - toInt a).toNat

instance : Keys Nat where
  toInt n := n
  shift a n := a + n
  shift_toInt _ _ _ _ := by simp

instance : Keys Int where
  toInt x := x
  shift a n := a + n
  shift_toInt _ _ _ _ := rfl

instance {m : Nat} : Keys (Fin m) where
  toInt a := a.val
  shift a n := if h : a.val + n < m then ⟨a.val + n, h⟩ else a
  shift_toInt a b n h := by
    have hb := b.isLt
    have : a.val + n < m := by omega
    simp [this]

@[simp] theorem toInt_nat (n : Nat) : toInt n = (n : Int) := rfl
@[simp] theorem toInt_int (x : Int) : toInt x = x := rfl
@[simp] theorem count_nat (a b : Nat) : count a b = b - a := by simp [count]
@[simp] theorem count_int (a b : Int) : count a b = (b - a).toNat := rfl

/-- The key type's own order agrees with the embedding, so a range written with `≤` and `<` on
keys is a range in `Int`. -/
class Order (K : Type) [LE K] [LT K] [Keys K] : Prop where
  le_iff : ∀ a b : K, a ≤ b ↔ toInt a ≤ toInt b
  lt_iff : ∀ a b : K, a < b ↔ toInt a < toInt b

instance : Order Nat where
  le_iff _ _ := by simp
  lt_iff _ _ := by simp

instance : Order Int where
  le_iff _ _ := Iff.rfl
  lt_iff _ _ := Iff.rfl

instance {m : Nat} : Order (Fin m) where
  le_iff a b := by simp [toInt, Fin.le_def]
  lt_iff a b := by simp [toInt, Fin.lt_def]

theorem Order.interval_iff {K : Type} [LE K] [LT K] [Keys K] [Order K] (lo x hi : K) :
    (lo ≤ x ∧ x < hi) ↔ (toInt lo ≤ toInt x ∧ toInt x < toInt hi) := by
  rw [Order.le_iff, Order.lt_iff]

end Keys

open Keys

/-- `P` holds exactly on the keys of `[lo, hi)`. -/
class KeyRange {K : Type} [Keys K] (P : K → Prop) where
  lo : K
  hi : K
  exact : ∀ x, P x ↔ toInt lo ≤ toInt x ∧ toInt x < toInt hi

/-- One requirement on the key `x` about to be drawn, in `Int`. -/
inductive Cut where
  | lower (v : Int)
  | upper (v : Int)
  | none
  deriving Repr, BEq

namespace Cut

/-- What a cut allows of `x`. Upper bounds are exclusive. -/
def holds : Cut → Int → Prop
  | .lower v, x => v ≤ x
  | .upper v, x => x < v
  | .none, _ => True

variable {K : Type} [Keys K]

/-- A child on `[a, x + c)` that needs `n` keys forces `toInt a + n - c ≤ x`. A child that needs no
keys says nothing, since an empty interval need not be well formed. -/
def below (a : K) (n c : Nat) : Cut := if n = 0 then .none else .lower (toInt a + n - c)

/-- A child on `[x + c, b)` that needs `n` keys forces `x < toInt b - n - c + 1`. -/
def above (b : K) (n c : Nat) : Cut := if n = 0 then .none else .upper (toInt b - n - c + 1)

theorem below_holds {a e : K} {x : Int} {n c : Nat} (he : toInt e = x + c) (h : n ≤ count a e) :
    (below a n c).holds x := by
  unfold below count at *
  split <;> simp only [holds] <;> omega

theorem above_holds {b s : K} {x : Int} {n c : Nat} (hs : toInt s = x + c) (h : n ≤ count s b) :
    (above b n c).holds x := by
  unfold above count at *
  split <;> simp only [holds] <;> omega

/-- An iteration count for a fixpoint floor (`W.floorFix k`) that a cut `below a _ c` on a key
drawn from `P` compares exactly. The cut compares the requirement `n` with `count a (x + c)` for
keys `x < hi`. Iteration `k` gives `min n k` or more (every call costs one), so with `k` past the
largest such count, a requirement it cuts short still empties the range, as the true one does. -/
def fuelBelow (P : K → Prop) [KeyRange P] (a : K) (c : Nat) : Nat :=
  count a (KeyRange.hi (P := P)) + c + 1

/-- The same for a cut `above b _ c`, which compares `n` with `count (x + c) b` for keys `x ≥ lo`. -/
def fuelAbove (P : K → Prop) [KeyRange P] (b : K) : Nat :=
  count (KeyRange.lo (P := P)) b + 1

end Cut

/-- The range `[lo, hi)` intersected with every cut, as `[l, u)`. -/
def bounds (lo hi : Int) : List Cut → Int × Int
  | [] => (lo, hi)
  | .lower v :: cs => let (l, u) := bounds lo hi cs; (max l v, u)
  | .upper v :: cs => let (l, u) := bounds lo hi cs; (l, min u v)
  | .none :: cs => bounds lo hi cs

/-- Intersection is exact: a key lies in the bounds iff it is in the range and meets every cut. -/
theorem bounds_iff (lo hi x : Int) (cs : List Cut) :
    ((bounds lo hi cs).1 ≤ x ∧ x < (bounds lo hi cs).2) ↔
      (lo ≤ x ∧ x < hi ∧ ∀ c ∈ cs, c.holds x) := by
  induction cs with
  | nil => simp [bounds]
  | cons c cs ih =>
    cases c with
    | lower v =>
      simp only [bounds, List.mem_cons, forall_eq_or_imp, Cut.holds]
      constructor
      · intro h
        obtain ⟨a, b, c⟩ := ih.mp ⟨by omega, h.2⟩
        exact ⟨a, b, by omega, c⟩
      · rintro ⟨a, b, c, d⟩
        have := ih.mpr ⟨a, b, d⟩
        omega
    | upper v =>
      simp only [bounds, List.mem_cons, forall_eq_or_imp, Cut.holds]
      constructor
      · intro h
        obtain ⟨a, b, c⟩ := ih.mp ⟨h.1, by omega⟩
        exact ⟨a, b, by omega, c⟩
      · rintro ⟨a, b, c, d⟩
        have := ih.mpr ⟨a, b, d⟩
        omega
    | none => simp only [bounds, List.mem_cons, forall_eq_or_imp, Cut.holds, true_and]; exact ih

/-- Draw a key uniformly from the keys of `P` that every cut allows; fail when there are none. -/
def drawKey {K : Type} [Keys K] (P : K → Prop) [KeyRange P] {G : Type → Type} [Gen G] [Specimen.Fail G]
    (cs : List Cut) : G K :=
  let lo := KeyRange.lo (P := P)
  let b := bounds (toInt lo) (toInt (KeyRange.hi (P := P))) cs
  if b.1 < b.2 then do
    let i ← chooseNat 0 ((b.2 - b.1).toNat - 1) (Nat.zero_le _)
    pure (shift lo ((b.1 - toInt lo).toNat + i))
  else Specimen.Fail.fail

/-- Every key a draw can return satisfies `P`: the offset stays inside the bounds, which lie inside
the range. -/
theorem drawKey_mem {K : Type} [Keys K] (P : K → Prop) [KeyRange P] (cs : List Cut) (i : Nat)
    (hlt : (bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).1 <
      (bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).2)
    (hle : i ≤ ((bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).2 -
      (bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).1).toNat - 1) :
    P (shift (KeyRange.lo (P := P))
      (((bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).1 -
        toInt (KeyRange.lo (P := P))).toNat + i)) := by
  have range := bounds_iff (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P)))
  have step := Keys.shift_toInt (KeyRange.lo (P := P)) (KeyRange.hi (P := P))
  apply (KeyRange.exact _).mpr
  generalize hb : bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs = b at *
  have h1 := (range b.1 cs).mp (by rw [hb]; omega)
  have h2 := (range (b.2 - 1) cs).mp (by rw [hb]; omega)
  have hs := step ((b.1 - toInt (KeyRange.lo (P := P))).toNat + i) (by omega)
  omega

/-- Narrowing keeps every key that meets the range and all cuts: the pulled-back requirements are
necessary, so no valid choice is lost. -/
theorem drawKey_preserves {K : Type} [Keys K] (P : K → Prop) [KeyRange P] (cs : List Cut) (x : K)
    (hx : P x) (hc : ∀ c ∈ cs, c.holds (toInt x)) :
    (bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).1 ≤ toInt x ∧
      toInt x < (bounds (toInt (KeyRange.lo (P := P))) (toInt (KeyRange.hi (P := P))) cs).2 := by
  have := (KeyRange.exact x).mp hx
  exact (bounds_iff _ _ _ cs).mpr ⟨this.1, this.2, hc⟩

end Specimen
