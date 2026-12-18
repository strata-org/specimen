import Specimen.Enum.Backtrack
import Specimen.Enum.Fail

/-!
# Total producers

`TotalFor α P` is a total producer of the values satisfying `P`: one terminating program,
polymorphic in its monad, with no size and no fuel. The monad offers only `pure`, `bind`, `fail` and
`backtrack`, so the program cannot give up or draw an unconstrained value, and Lean checks its
termination.

Its law `run_holds` holds at every monad with a `LawfulHolds` semantics: the values it can give are
exactly those satisfying `P`. Readings:

* `LazyM`, a lazy stream whose tails are kept once computed: whether some value is accepted,
  stopping at the first (`any`). A checker searches with this, and it gives `Decidable (∃ x, P x)`.
* `AnyM`, `(α → Bool) → Bool`: the same search without sharing.
* `ListM`: all the values (`all`).
* any generator monad, such as `Specimen.Correctness.SGen`.

Derived for enumerators under `specimen.emitTotal`; given here for a finite type's values
(`AllValues`) and an equation's one solution.
-/

namespace Specimen

universe u v

/-! ## The semantics a total program's law is stated against -/

/-- `Holds m Q`: some value `m` can give satisfies `Q`. One rule for each operation a total program
    uses: `pure`, `bind`, `fail`, and `backtrack`, the union of its branches of positive weight. -/
class LawfulHolds (G : Type u → Type v) [Monad G] [Fail G] [Backtrack G] where
  Holds {α : Type u} : G α → (α → Prop) → Prop
  holds_pure {α : Type u} {a : α} {Q : α → Prop} : Holds (pure a) Q ↔ Q a
  holds_bind {α β : Type u} {m : G α} {f : α → G β} {Q : β → Prop} :
    Holds (m >>= f) Q ↔ Holds m (fun a => Holds (f a) Q)
  holds_fail {α : Type u} {Q : α → Prop} : ¬ Holds (Fail.fail : G α) Q
  holds_backtrack {α : Type u} {bs : List (Nat × (Unit → G α))} {Q : α → Prop} :
    Holds (Backtrack.backtrack bs) Q ↔ ∃ b ∈ bs, 0 < b.1 ∧ Holds (b.2 ()) Q
  holds_dedup {α : Type u} [DecidableEq α] {m : G α} {Q : α → Prop} :
    Holds (Backtrack.dedup m) Q ↔ Holds m Q := by intros; exact Iff.rfl

export LawfulHolds (Holds)

/-- A total producer of the values satisfying `P`, at any monad on their universe. -/
class TotalFor (α : Type u) (P : α → Prop) where
  run : ∀ {G : Type u → Type u} [Monad G] [Fail G] [Backtrack G], G α
  run_holds : ∀ {G : Type u → Type u} [Monad G] [Fail G] [Backtrack G] [LawfulHolds G] (Q : α → Prop),
    Holds (run (G := G)) Q ↔ ∃ x, P x ∧ Q x

/-! ## The combinators derived total programs are written with, and their rules -/

namespace Total

variable {G : Type u → Type v} [Monad G] [Fail G] [Backtrack G] {α : Type u}

/-- Either branch: a rule's alternatives. -/
def orElse (a b : G α) : G α := Backtrack.backtrack [(1, fun _ => a), (1, fun _ => b)]

/-- Either branch, each picked in proportion to its weight. Weights are at least `1`: a branch of
    weight `0` would be unreachable, and the law would not be exact. -/
def orElseW (wl wr : Nat) (a b : G α) : G α :=
  Backtrack.backtrack [(max 1 wl, fun _ => a), (max 1 wr, fun _ => b)]

/-- `k` if the check `b` holds. -/
def guard (b : Bool) (k : G α) : G α := match b with
  | true => k
  | false => Fail.fail

/-- The weight that marks a one-branch `backtrack` as `once`: a search whose solutions are all
    equivalent (`specimen.totalOnce`), so that a reading may keep only the first. A lawful reading
    sees one branch of positive weight, the search itself (`holds_once`). -/
def onceWeight : Nat := 7919

/-- The search `m`, marked as one whose solutions are all equivalent. -/
def once (m : G α) : G α := Backtrack.backtrack [(onceWeight, fun _ => m)]

/-- `once`, with repeated values dropped where the reading lists them (`specimen.totalDedup`). -/
def onceD [DecidableEq α] (m : G α) : G α := Backtrack.dedup (once m)

variable [LawfulHolds G]

theorem holds_orElse {a b : G α} {Q : α → Prop} : Holds (orElse a b) Q ↔ Holds a Q ∨ Holds b Q := by
  simp only [orElse, LawfulHolds.holds_backtrack, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨_, hb, _, h⟩ => by rcases hb with rfl | rfl <;> simp_all,
    fun h => h.elim (fun h => ⟨_, .inl rfl, Nat.one_pos, h⟩) (fun h => ⟨_, .inr rfl, Nat.one_pos, h⟩)⟩

theorem holds_orElseW {wl wr : Nat} {a b : G α} {Q : α → Prop} :
    Holds (orElseW wl wr a b) Q ↔ Holds a Q ∨ Holds b Q := by
  simp only [orElseW, LawfulHolds.holds_backtrack, List.mem_cons, List.not_mem_nil, or_false]
  have hl : 0 < max 1 wl := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have hr : 0 < max 1 wr := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  exact ⟨fun ⟨_, hb, _, h⟩ => by rcases hb with rfl | rfl <;> simp_all,
    fun h => h.elim (fun h => ⟨_, .inl rfl, hl, h⟩) (fun h => ⟨_, .inr rfl, hr, h⟩)⟩

theorem holds_guard {b : Bool} {k : G α} {Q : α → Prop} : Holds (guard b k) Q ↔ b = true ∧ Holds k Q := by
  cases b
  · simp only [guard, Bool.false_eq_true, false_and, iff_false]; exact LawfulHolds.holds_fail
  · simp only [guard, true_and]

theorem holds_once {m : G α} {Q : α → Prop} : Holds (once m) Q ↔ Holds m Q := by
  simp only [once, LawfulHolds.holds_backtrack, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun ⟨_, hb, _, h⟩ => by subst hb; exact h,
    fun h => ⟨_, rfl, show 0 < onceWeight by decide, h⟩⟩

theorem holds_onceD [DecidableEq α] {m : G α} {Q : α → Prop} : Holds (onceD m) Q ↔ Holds m Q := by
  rw [onceD, LawfulHolds.holds_dedup, holds_once]

end Total

/-! ## Readings -/

/-- A search: whether some value satisfies the continuation, stopping at the first. -/
def AnyM (α : Type u) : Type u := (α → Bool) → Bool

instance : Monad AnyM where
  pure a := fun k => k a
  bind m f := fun k => m (fun a => f a k)
instance : Fail AnyM := ⟨fun _ => false⟩
instance : Backtrack AnyM where
  backtrack bs k := bs.any fun b => decide (0 < b.1) && b.2 () k

open Classical in
instance : LawfulHolds AnyM where
  Holds m Q := m (fun x => decide (Q x)) = true
  holds_pure := by simp [pure]
  holds_bind := by simp [bind]
  holds_fail := by simp [Fail.fail]
  holds_backtrack := by simp [Backtrack.backtrack, List.any_eq_true]

/-- At the search, `Holds` is the continuation's answer. -/
theorem anyM_iff {α : Type u} (m : AnyM α) (k : α → Bool) : m k = true ↔ Holds m (fun x => k x = true) := by
  simp [Holds, LawfulHolds.Holds]

/-- Values one at a time, the rest computed when first asked for and then kept (`Thunk`). A search
    that several branches share is a value here, so it runs once; at `AnyM` it is a function, run again
    for each branch, which is exponential in how deeply such searches nest. -/
inductive Total.Stream (α : Type u) where
  | nil
  | cons (a : α) (t : Thunk (Total.Stream α))

namespace Total.Stream

variable {α β : Type u}

@[simp] theorem thunk_get_mk (f : Unit → α) : (Thunk.mk f).get = f () := rfl

def toList : Stream α → List α
  | nil => []
  | cons a t => a :: toList t.get

def app : Stream α → Thunk (Stream α) → Stream α
  | nil, ys => ys.get
  | cons a t, ys => cons a (Thunk.mk fun _ => app t.get ys)

def bnd : Stream α → (α → Stream β) → Stream β
  | nil, _ => nil
  | cons a t, f => app (f a) (Thunk.mk fun _ => bnd t.get f)

def alts : List (Nat × (Unit → Stream α)) → Stream α
  | [] => nil
  | b :: bs => if 0 < b.1 then app (b.2 ()) (Thunk.mk fun _ => alts bs) else alts bs

/-- Whether some value is accepted, stopping at the first. -/
def any (k : α → Bool) : Stream α → Bool
  | nil => false
  | cons a t => k a || any k t.get

/-- The values not in `seen`, each once, in order. -/
def dedupFrom [DecidableEq α] (seen : List α) : Stream α → Stream α
  | nil => nil
  | cons a t => if a ∈ seen then dedupFrom seen t.get else cons a (Thunk.mk fun _ => dedupFrom (a :: seen) t.get)

theorem mem_dedupFrom [DecidableEq α] : ∀ (seen : List α) (m : Stream α) (x : α),
    x ∈ (dedupFrom seen m).toList ↔ x ∈ m.toList ∧ x ∉ seen
  | seen, nil, x => by simp [dedupFrom, toList]
  | seen, cons a t, x => by
    by_cases ha : a ∈ seen
    · simp only [dedupFrom, ha, ite_true, mem_dedupFrom seen t.get x, toList, List.mem_cons]
      constructor
      · exact fun ⟨h, hn⟩ => ⟨.inr h, hn⟩
      · rintro ⟨rfl | h, hn⟩
        · exact absurd ha hn
        · exact ⟨h, hn⟩
    · simp only [dedupFrom, ha, ite_false, toList, thunk_get_mk, List.mem_cons, mem_dedupFrom (a :: seen) t.get x]
      by_cases hx : x = a
      · subst hx; simp [ha]
      · simp [hx]

theorem toList_app : ∀ (xs : Stream α) (ys : Thunk (Stream α)),
    (app xs ys).toList = xs.toList ++ ys.get.toList
  | nil, ys => by simp [app, toList]
  | cons a t, ys => by simp [app, toList, toList_app t.get ys]

theorem toList_bnd : ∀ (m : Stream α) (f : α → Stream β),
    (bnd m f).toList = m.toList.flatMap fun a => (f a).toList
  | nil, f => by simp [bnd, toList]
  | cons a t, f => by simp [bnd, toList, toList_app, toList_bnd t.get f]

theorem toList_alts : ∀ (bs : List (Nat × (Unit → Stream α))),
    (alts bs).toList = (bs.filter (0 < ·.1)).flatMap fun b => (b.2 ()).toList
  | [] => by simp [alts, toList]
  | b :: bs => by by_cases h : 0 < b.1 <;> simp [alts, h, toList_app, toList_alts bs]

theorem any_eq : ∀ (k : α → Bool) (m : Stream α), any k m = m.toList.any k
  | k, nil => by simp [any, toList]
  | k, cons a t => by simp [any, toList, any_eq k t.get]

end Total.Stream

/-- A search over `Total.Stream`: like `ListM`, but lazy and shared. -/
abbrev LazyM (α : Type u) : Type u := Total.Stream α

instance : Monad LazyM where
  pure a := Total.Stream.cons a (Thunk.pure .nil)
  bind := Total.Stream.bnd
instance : Fail LazyM := ⟨Total.Stream.nil⟩
instance : Backtrack LazyM where
  backtrack := Total.Stream.alts
  dedup m := Total.Stream.dedupFrom [] m

instance : LawfulHolds LazyM where
  Holds m Q := ∃ x ∈ Total.Stream.toList (m : Total.Stream _), Q x
  holds_pure := by simp [pure, Total.Stream.toList, Thunk.pure]
  holds_bind := by
    simp only [bind, Total.Stream.toList_bnd, List.mem_flatMap]
    exact ⟨fun ⟨x, ⟨a, ha, hx⟩, q⟩ => ⟨a, ha, x, hx, q⟩, fun ⟨a, ha, x, hx, q⟩ => ⟨x, ⟨a, ha, hx⟩, q⟩⟩
  holds_fail := by simp [Fail.fail, Total.Stream.toList]
  holds_backtrack := by
    simp only [Backtrack.backtrack, Total.Stream.toList_alts, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨fun ⟨x, ⟨b, ⟨hb, hw⟩, hx⟩, q⟩ => ⟨b, hb, hw, x, hx, q⟩,
      fun ⟨b, hb, hw, x, hx, q⟩ => ⟨x, ⟨b, ⟨hb, hw⟩, hx⟩, q⟩⟩
  holds_dedup := by
    intro _ _ m Q
    simp only [Backtrack.dedup, Total.Stream.mem_dedupFrom, List.not_mem_nil, not_false_eq_true, and_true]

/-- Whether some value of the search `m` is accepted by `k`, stopping at the first. -/
def lazyAny {α : Type u} (m : LazyM α) (k : α → Bool) : Bool := Total.Stream.any k m

theorem lazyAny_iff {α : Type u} (m : LazyM α) (k : α → Bool) :
    lazyAny m k = true ↔ Holds m (fun x => k x = true) := by
  simp [lazyAny, Total.Stream.any_eq, Holds, LawfulHolds.Holds, List.any_eq_true]

/-- Every value, in order. -/
abbrev ListM (α : Type u) : Type u := List α

instance : Monad ListM where
  pure a := [a]
  bind m f := List.flatMap f m
instance : Fail ListM := ⟨fun {α} => ([] : List α)⟩
instance : Backtrack ListM where
  backtrack bs := (bs.filter (0 < ·.1)).flatMap fun b => b.2 ()
  dedup m := List.eraseDups (m : List _)

instance : LawfulHolds ListM where
  Holds m Q := ∃ x ∈ (m : List _), Q x
  holds_pure := by simp [pure]
  holds_bind := by
    simp only [bind, List.mem_flatMap]
    exact ⟨fun ⟨x, ⟨a, ha, hx⟩, q⟩ => ⟨a, ha, x, hx, q⟩, fun ⟨a, ha, x, hx, q⟩ => ⟨x, ⟨a, ha, hx⟩, q⟩⟩
  holds_fail := by simp [Fail.fail]
  holds_backtrack := by
    simp only [Backtrack.backtrack, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨x, ⟨b, ⟨hb, hw⟩, hx⟩, q⟩ => ⟨b, hb, hw, x, hx, q⟩,
      fun ⟨b, hb, hw, x, hx, q⟩ => ⟨x, ⟨b, ⟨hb, hw⟩, hx⟩, q⟩⟩
  holds_dedup := by
    intro _ _ m Q
    simp only [Backtrack.dedup, List.mem_eraseDups]

namespace TotalFor

variable {α : Type u} {P : α → Prop} [TotalFor α P]

/-- Whether some value satisfying `P` is accepted by `k`. -/
def any (k : α → Bool) : Bool := lazyAny (run (P := P) (G := LazyM)) k

theorem any_iff (k : α → Bool) : any (P := P) k = true ↔ ∃ x, P x ∧ k x = true := by
  rw [any, lazyAny_iff]
  exact run_holds (P := P) (G := LazyM) (fun x => k x = true)

/-- A witness found: the search accepts. -/
theorem any_of {k : α → Bool} (x : α) (hx : P x) (h : k x = true) : any (P := P) k = true :=
  (any_iff k).mpr ⟨x, hx, h⟩

/-- The values satisfying `P`, all of them. -/
def all : List α := run (P := P) (G := ListM)

theorem mem_all (x : α) : x ∈ all (P := P) ↔ P x := by
  have := run_holds (P := P) (G := ListM) (· = x)
  simpa [all, Holds, LawfulHolds.Holds] using this

/-- Whether some value satisfies `P`, stopping at the first. -/
def nonempty : Bool := any (P := P) fun _ => true

theorem nonempty_of {x : α} (hx : P x) : nonempty (P := P) = true :=
  any_of x hx rfl

/-- One of `P`'s values, each with the same weight. -/
def uniform {G : Type u → Type v} [Monad G] [Backtrack G] : G α :=
  Backtrack.backtrack ((all (P := P)).map fun x => (1, fun _ => pure x))

/-- A search whose continuation also gets the proof that its value satisfies `P` (decided again),
    for a recursive call that terminates by what `P` says of the value's size. -/
def anyD [DecidablePred P] (k : (x : α) → P x → Bool) : Bool :=
  any (P := P) fun x => if h : P x then k x h else false

theorem anyD_iff [DecidablePred P] (k : (x : α) → P x → Bool) :
    anyD k = true ↔ ∃ x, ∃ h : P x, k x h = true := by
  unfold anyD
  rw [any_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [dif_pos hx] at h
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by rw [dif_pos hx]; exact h⟩

/-- `anyD`'s counterpart in a total program, at any monad. -/
def runD [DecidablePred P] {G : Type u → Type u} [Monad G] [Fail G] [Backtrack G] {β : Type u}
    (k : (x : α) → P x → G β) : G β :=
  run (P := P) >>= fun x => if h : P x then k x h else Fail.fail

theorem holds_runD [DecidablePred P] {G : Type u → Type u} [Monad G] [Fail G] [Backtrack G] [LawfulHolds G]
    {β : Type u} {k : (x : α) → P x → G β} {Q : β → Prop} :
    Holds (runD k) Q ↔ ∃ x, ∃ h : P x, Holds (k x h) Q := by
  unfold runD
  rw [LawfulHolds.holds_bind, run_holds]
  constructor
  · rintro ⟨x, hx, h⟩
    simp only [dif_pos hx] at h
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, by simp only [dif_pos hx]; exact h⟩

end TotalFor

/-- Whether some value satisfies `P`. -/
instance {α : Type u} {P : α → Prop} [TotalFor α P] : Decidable (∃ x, P x) :=
  decidable_of_iff (TotalFor.any (P := P) (fun _ => true) = true) (by rw [TotalFor.any_iff]; simp)

/-- Whether a value satisfies `P`, by searching its total producer for it. This gives
    `TotalFor.anyD` its `DecidablePred` when the relation has no checker of its own. -/
instance (priority := low) TotalFor.decidablePred {α : Type u} {P : α → Prop} [TotalFor α P] [DecidableEq α] :
    DecidablePred P := fun x =>
  decidable_of_iff (TotalFor.any (P := P) (fun y => decide (y = x)) = true) (by rw [TotalFor.any_iff]; simp)

/-! ## Total producers given here -/

/-- Every value of a finite type, listed. -/
class AllValues (α : Type u) where
  all : List α
  complete : ∀ x, x ∈ all

/-- A value of a finite type, drawn: all of them, one branch each. -/
instance {α : Type u} [AllValues α] : TotalFor α (fun _ => True) where
  run := Backtrack.backtrack (AllValues.all.map fun x => (1, fun _ => pure x))
  run_holds Q := by
    simp only [LawfulHolds.holds_backtrack, List.mem_map, true_and]
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, _, h⟩
      exact ⟨x, LawfulHolds.holds_pure.mp h⟩
    · rintro ⟨x, h⟩
      exact ⟨_, ⟨x, AllValues.complete x, rfl⟩, Nat.one_pos, LawfulHolds.holds_pure.mpr h⟩

instance : AllValues Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

/-- A total producer from candidates: the values of `l` that satisfy `P`, each with weight 1, given
    that every value satisfying `P` is in `l`. For a hand-written relation whose values come from its
    inputs (a map's entries, a list's elements); `h` is usually by `candidates`. -/
def TotalFor.ofCandidates {α : Type u} {P : α → Prop} [DecidablePred P] (l : List α)
    (h : ∀ x, P x → x ∈ l) : TotalFor α P where
  run := Backtrack.backtrack (l.map fun x => (1, fun _ => if P x then pure x else Fail.fail))
  run_holds Q := by
    simp only [LawfulHolds.holds_backtrack, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, _, rfl⟩, _, hb⟩
      by_cases hp : P x
      · simp only [hp, ite_true] at hb
        exact ⟨x, hp, LawfulHolds.holds_pure.mp hb⟩
      · simp only [hp, ite_false] at hb
        exact absurd hb LawfulHolds.holds_fail
    · rintro ⟨x, hp, hq⟩
      refine ⟨_, ⟨x, h x hp, rfl⟩, Nat.one_pos, ?_⟩
      simp only [hp, ite_true]
      exact LawfulHolds.holds_pure.mpr hq

/-- Proves `TotalFor.ofCandidates`'s side condition by cases or induction on the relation. -/
macro "candidates" : tactic => `(tactic| (
  intro x h
  -- a tuple of outputs is taken apart first, so that `induction` generalizes its components
  first
    | (rcases x with ⟨_, _, _⟩
       dsimp only at h
       first | (induction h <;> simp_all; done) | (cases h <;> simp_all; done))
    | (rcases x with ⟨_, _⟩
       dsimp only at h
       first | (induction h <;> simp_all; done) | (cases h <;> simp_all; done))
    | (induction h <;> simp_all; done)
    | (cases h <;> simp_all; done)
    | (simp_all; done)))

/-- An equation's one solution: `x = e` searched for `x`. -/
instance {α : Type u} (e : α) : TotalFor α (fun x => x = e) where
  run := pure e
  run_holds _ := by
    rw [LawfulHolds.holds_pure]
    exact ⟨fun h => ⟨e, rfl, h⟩, fun ⟨_, hx, h⟩ => hx ▸ h⟩

/-- `e = x` searched for `x`. -/
instance {α : Type u} (e : α) : TotalFor α (fun x => e = x) where
  run := pure e
  run_holds _ := by
    rw [LawfulHolds.holds_pure]
    exact ⟨fun h => ⟨e, rfl, h⟩, fun ⟨_, hx, h⟩ => hx ▸ h⟩

end Specimen
