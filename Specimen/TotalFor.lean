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

* `AnyM`, `(α → Bool) → Bool`: whether some value is accepted, stopping at the first (`any`). A
  checker searches with this, and it gives `Decidable (∃ x, P x)`.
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

end Total

/-! ## Readings -/

/-- A search: whether some value satisfies the continuation, stopping at the first. -/
def AnyM (α : Type u) : Type u := (α → Bool) → Bool

instance : Monad AnyM where
  pure a := fun k => k a
  bind m f := fun k => m (fun a => f a k)
instance : Fail AnyM := ⟨fun _ => false⟩
instance : Backtrack AnyM := ⟨fun bs k => bs.any fun b => decide (0 < b.1) && b.2 () k⟩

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

/-- Every value, in order. -/
abbrev ListM (α : Type u) : Type u := List α

instance : Monad ListM where
  pure a := [a]
  bind m f := List.flatMap f m
instance : Fail ListM := ⟨fun {α} => ([] : List α)⟩
instance : Backtrack ListM := ⟨fun bs => (bs.filter (0 < ·.1)).flatMap fun b => b.2 ()⟩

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

namespace TotalFor

variable {α : Type u} {P : α → Prop} [TotalFor α P]

/-- Whether some value satisfying `P` is accepted by `k`. -/
def any (k : α → Bool) : Bool := run (P := P) (G := AnyM) k

theorem any_iff (k : α → Bool) : any (P := P) k = true ↔ ∃ x, P x ∧ k x = true := by
  have := run_holds (P := P) (G := AnyM) (fun x => k x = true)
  simpa [any, Holds, LawfulHolds.Holds] using this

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
