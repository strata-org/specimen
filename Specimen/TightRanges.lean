import Basalt.Combinators

namespace Specimen.TightRanges

/-- A prepared computation that needs randomness, but has no failure or backtracking operations. -/
abbrev Draw (α : Type) := ∀ {G : Type → Type} [Gen G], G α

/-- Consecutive permitted keys, with one already prepared computation for each key.
    Sampling uses [lo, lo + choices.size), rather than the original broad key range. -/
structure Run (α : Type) where
  lo : Nat
  choices : Array (Draw α)
  nonempty : 0 < choices.size

def Run.hi (r : Run α) : Nat := r.lo + r.choices.size

def Run.draw (r : Run α) : Draw α := fun {G} _ => do
  let key ← (RandomChoice.choose r.lo (r.hi - 1) (by have := r.nonempty; unfold Run.hi; omega) : G _)
  let i := key.down.val - r.lo
  have h : i < r.choices.size := by
    have hlo : r.lo ≤ key.down.val := key.down.property.1
    have hhi : key.down.val ≤ r.lo + r.choices.size - 1 := key.down.property.2
    have hn := r.nonempty
    change key.down.val - r.lo < r.choices.size
    omega
  r.choices[i] (G := G)

/-- Group an increasing list of viable keys into maximal consecutive runs. Missing keys split runs;
    they are never filled in by taking the minimum and maximum of a disconnected set. -/
def runs (xs : List (Nat × Draw α)) : List (Run α) := Id.run do
  let mut out : List (Run α) := []
  let mut current : Option (Run α) := none
  for (key, draw) in xs do
    match current with
    | none => current := some ⟨key, #[draw], by simp⟩
    | some r =>
      if key == r.hi then
        current := some ⟨r.lo, r.choices.push draw, by simp⟩
      else
        out := out ++ [r]
        current := some ⟨key, #[draw], by simp⟩
  return out ++ current.toList

/-- Prepare one total generator from a nonempty list of permitted runs. -/
def select (rs : List (Run α)) (h : rs ≠ []) : Draw α := fun {G} _ => do
  have hn : 0 < rs.length := List.length_pos_iff.mpr h
  let idx ← (RandomChoice.choose 0 (rs.length - 1) (Nat.zero_le _) : G _)
  have hb : idx.down.val < rs.length := by have := idx.down.property; omega
  let r := rs[idx.down.val]
  r.draw

end Specimen.TightRanges
