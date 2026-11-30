import Specimen.Correctness.CheckComplete
import Specimen.Correctness.TotalLaws
import Specimen.Correctness.SoundOf

/-!
# A total producer as a sized enumerator and generator

A `TotalFor` provides an `EnumFor` and a `BacktrackGenFor` that ignore their sizes, at low priority
so that a derived fuelled instance wins where both exist. Their laws follow from `run_holds` at every
size: both are sound and complete, and the enumeration is exhaustive.
-/

namespace Specimen.Correctness

open Specimen

variable {α : Type} {P : α → Prop} [TotalFor α P]

/-- A `backtrack` over the values, whose search the checker laws (`SearchHits`, `SearchFinds`) cover;
    the program itself has no such laws at `Search`. -/
instance (priority := low) instEnumForOfTotal : EnumFor α P := ⟨fun _ _ => TotalFor.uniform (P := P)⟩

instance (priority := low) instBacktrackGenForOfTotal : BacktrackGenFor α P := ⟨fun _ _ => TotalFor.run (P := P)⟩

instance : @EnumExhaustive α P instEnumForOfTotal where
  produces _ _ _ hx := produces_uniform_iff.mpr hx

omit [TotalFor α P] in
theorem weighted_pure_hits (l : List α) : GenRel.Weighted @SearchHits
    (l.map fun x => (1, fun _ => (pure x : SGen α))) (l.map fun x => (1, fun _ => (pure x : Search α))) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (SearchHits.pure x) ih

omit [TotalFor α P] in
theorem weighted_pure_finds (l : List α) : GenRel.Weighted @SearchFinds
    (l.map fun x => (1, fun _ => (pure x : Search α))) (l.map fun x => (1, fun _ => (pure x : SGen α))) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => exact .cons (SearchFinds.pure x) ih

/-- A checker's search of the adapter finds what its enumeration produces (completeness). -/
instance : @EnumForSearch α P instEnumForOfTotal where
  hits _ _ := SearchHits.backtrack (weighted_pure_hits _)

/-- What a checker's search of the adapter finds, its enumeration produces (soundness; a walk rule). -/
@[specimen_sound, gen_rule]
theorem totalFor_enum_searchFinds (s l : Nat) :
    SearchFinds (@EnumFor.enum α P instEnumForOfTotal Search _ _ _ _ _ _ s l)
      (@EnumFor.enum α P instEnumForOfTotal SGen _ _ _ _ _ _ s l) :=
  SearchFinds.backtrack (weighted_pure_finds _)

/-- A search of the adapter finds what its enumeration produces (completeness; a walk rule). -/
@[gen_rule]
theorem totalFor_enum_searchHits (s l : Nat) :
    SearchHits (@EnumFor.enum α P instEnumForOfTotal SGen _ _ _ _ _ _ s l)
      (@EnumFor.enum α P instEnumForOfTotal Search _ _ _ _ _ _ s l) :=
  SearchHits.backtrack (weighted_pure_hits _)

/-- The adapter's enumeration produces only values satisfying `P` (soundness of its callers). -/
@[specimen_sound]
theorem totalFor_enum_sound (s l : Nat) :
    succObs.spec (@EnumFor.enum α P instEnumForOfTotal SGen _ _ _ _ _ _ s l) fun x => P x :=
  fun _ h => produces_uniform_iff.mp h

instance : @BacktrackGenForSound α P instBacktrackGenForOfTotal where
  sound _ _ _ h := produces_run_iff.mp h

instance : @BacktrackGenForComplete α P instBacktrackGenForOfTotal where
  complete _ hx := ⟨0, fun _ _ _ _ => produces_run_iff.mpr hx⟩

/-- The law the soundness proofs of the generators that call the adapter use. -/
@[specimen_sound]
theorem totalFor_gen_sound (s l : Nat) :
    succObs.spec (@BacktrackGenFor.gen α P instBacktrackGenForOfTotal SGen _ _ _ _ _ _ s l) fun x => P x :=
  fun _ h => produces_run_iff.mp h

/-- A checker's search of the adapter accepts only at a value satisfying `P` that the continuation
    accepts. `check_hyps` reads `CheckerSearch.search … = .ok true` by it. -/
@[specimen_sound]
theorem totalFor_search_sound (s l : Nat) {k : α → Except Plausible.GenError Bool}
    (h : ((@EnumFor.enum α P instEnumForOfTotal Search _ _ _ _ _ _ s l).run
      (Verdict.ofCheck ∘ k)).toCheckBounded = .ok true) :
    ∃ a, P a ∧ k a = .ok true :=
  search_accepts (totalFor_enum_searchFinds s l) (totalFor_enum_sound s l) h

end Specimen.Correctness
