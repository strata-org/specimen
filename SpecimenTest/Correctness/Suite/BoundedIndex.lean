import SpecimenTest.Correctness.Suite.Prelude

/-! Indices bounded by premises that are not inductives (`<`, `≤`), drawn from their total producers
by the Basalt generator, with every law proved. -/

open Basalt Specimen.Correctness

set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option specimen.richOutput false

namespace Suite.BoundedIndex

instance (n : Nat) : Specimen.TotalFor Nat (fun k => k < n) :=
  Specimen.TotalFor.ofCandidates (List.range n) fun _ h => List.mem_range.mpr h

instance (n : Nat) : Specimen.TotalFor Nat (fun k => k ≤ n) :=
  Specimen.TotalFor.ofCandidates (List.range (n + 1)) fun _ h => List.mem_range.mpr (Nat.lt_succ_of_le h)

inductive PickAt : List Nat → Nat → List Nat → Prop where
  | none : ∀ xs, PickAt xs 0 []
  | head : ∀ x xs, PickAt (x :: xs) 1 [x]
  | tail : ∀ x xs i ps, PickAt xs (i + 1) ps → PickAt (x :: xs) (i + 2) ps

/-- A: the index under `<`, used again under `id`. -/
inductive PickA : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → PickA xs ps

/-- B: two indices, each bounded. -/
inductive Pair : Nat → Nat → Nat × Nat → Prop where
  | mk : ∀ a b, Pair a b (a, b)

inductive PickB : Nat → Nat → Nat × Nat → Prop where
  | mk : ∀ n m i j p, i < n → j < m → Pair (id i) (id j) p → PickB n m p

/-- C: the index under `≤`. -/
inductive PickC : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i ≤ xs.length → PickAt xs (id i) ps → PickC xs ps

/-- D: polymorphic in the elements. -/
inductive PickAtP {α : Type} : List α → Nat → List α → Prop where
  | none : ∀ xs, PickAtP xs 0 []
  | head : ∀ x xs, PickAtP (x :: xs) 1 [x]
  | tail : ∀ x xs i ps, PickAtP xs (i + 1) ps → PickAtP (x :: xs) (i + 2) ps

inductive PickD {α : Type} : List α → List α → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAtP xs (id i) ps → PickD xs ps

/-- E: the index twice in the bounding premise: no total draw, so it is guessed, as before. -/
inductive PickE : Nat → Nat → Prop where
  | mk : ∀ n i, i + i < n → PickE n i

/-- F: another premise could produce the index too. -/
inductive Q : Nat → List Nat → Prop where
  | mk : ∀ i, Q i [i]

inductive PickF : Nat → List Nat → Prop where
  | mk : ∀ n i ps, i < n → Q i ps → PickF n ps

/-- G: the index an output as well. -/
inductive PickG : List Nat → Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → PickG xs i ps

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun xs => ∃ ps, PickA xs ps), generator (fun n m => ∃ p, PickB n m p),
  generator (fun xs => ∃ ps, PickC xs ps), generator (fun n => ∃ i, PickE n i),
  generator (fun n => ∃ ps, PickF n ps), generator (fun xs => ∃ i ps, PickG xs i ps)

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun (xs : List Nat) => ∃ ps, PickD xs ps)

/-- H: as A, without total programs: its checker searches for the index through the bounding
    premise's `EnumFor`, Basalt's built-in `instEnumForNatLt`. -/
inductive PickH : List Nat → List Nat → Prop where
  | mk : ∀ xs i ps, i < xs.length + 1 → PickAt xs (id i) ps → PickH xs ps

set_option specimen.emitTotal false in
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual checker (fun xs ps => PickH xs ps)

example : DecOpt (PickH [1, 2] [2]) := inferInstance

/-- I: a premise that is not an inductive and whose only producer is a hand-written `TotalFor`: the
    checker searches through the adapter (`instEnumForOfTotal`), whose law `totalFor_search_sound`
    reads it. -/
def Gap (n i : Nat) : Prop := i + 2 < n

instance (n i : Nat) : Decidable (Gap n i) := inferInstanceAs (Decidable (i + 2 < n))

instance (n : Nat) : Specimen.TotalFor Nat (fun i => Gap n i) :=
  Specimen.TotalFor.ofCandidates (List.range n) fun _ h => List.mem_range.mpr (by unfold Gap at h; omega)

inductive PickI : Nat → List Nat → Prop where
  | mk : ∀ n i, Gap n i → PickI n [id i]

set_option specimen.emitTotal false in
set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual checker (fun n xs => PickI n xs)

example : DecOpt (PickI 5 [2]) := inferInstance

/-- J: two values drawn at once from one premise that is not an inductive, through its hand-written
    `TotalFor` of the pair. Its laws are proved at the default heartbeats: the laws of the equal
    pair's instance, about the same type, are left out of them (`relevantTaggedFacts`). -/
def Two (n i j : Nat) : Prop := i < n ∧ j < n

instance (n i j : Nat) : Decidable (Two n i j) := inferInstanceAs (Decidable (i < n ∧ j < n))

instance (n : Nat) : Specimen.TotalFor (Nat × Nat) (fun p => Two n p.1 p.2) :=
  Specimen.TotalFor.ofCandidates ((List.range n).flatMap fun i => (List.range n).map (i, ·))
    fun p h => by
      obtain ⟨i, j⟩ := p
      simp only [Two] at h
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨i, h.1, j, h.2, rfl⟩

inductive PickJ : Nat → List Nat → Prop where
  | mk : ∀ n i j, Two n i j → PickJ n [id i, id j]

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.deferComplete true in
set_option specimen.deferSound true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
derive_mutual generator (fun n => ∃ xs, PickJ n xs), enumerator (fun n => ∃ xs, PickJ n xs),
  checker (fun n xs => PickJ n xs)

-- Total programs, each drawing its index uniformly from the bounding premise's producer.
example (xs : List Nat) : Specimen.TotalFor (List Nat) (fun ps => PickA xs ps) := inferInstance
example (n m : Nat) : Specimen.TotalFor (Nat × Nat) (fun p => PickB n m p) := inferInstance
example (xs : List Nat) : Specimen.TotalFor (List Nat) (fun ps => PickC xs ps) := inferInstance
example (xs : List Nat) : Specimen.TotalFor (List Nat) (fun ps => PickD xs ps) := inferInstance
example (xs : List Nat) : Specimen.TotalFor (Nat × List Nat) (fun p => PickG xs p.1 p.2) := inferInstance

#specimen_blocks
set_option specimen.parallelProofs true
#specimen_prove_sound
#specimen_prove_all_but []
#specimen_audit ""

end Suite.BoundedIndex
