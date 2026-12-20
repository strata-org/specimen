import Specimen.Correctness.SymbolicAVLBounds

/-!
The generator now uses symbolic arithmetic bounds. This replaces the earlier prototype that scanned
candidate keys and called RecursiveTreeSummary.avl. No candidate enumeration or subtree preparation
is used by these definitions. Evaluating mass enumerates random outcomes only to TEST the generator.

Run: lake env lean Specimen/Correctness/TightAVLGenerator.lean
-/

namespace TightAVLGenerator

abbrev prepare := SymbolicAVLBounds.prepare
abbrev mass := SymbolicAVLBounds.mass
abbrev pivotRanges := SymbolicAVLBounds.pivotRanges

-- Each range is computed from two child floors and arithmetic on the endpoints.
#eval pivotRanges 2 1 0 5 -- [(2,4)]
#eval pivotRanges 1 2 0 5 -- [(1,3)]
#eval pivotRanges 2 2 0 5 -- [(2,3)]
#eval pivotRanges 2 2 0 4 -- []: this constructor cannot fit.

-- This does the same amount of bounds work as the small interval above: no billion-key scan.
#eval pivotRanges 2 1 0 1000000000 -- [(2,999999999)]

#eval mass 3 0 4 -- some 1: exact success probability is one.
#eval mass 3 0 3 -- none: impossible input rejected by the symbolic capacity condition.

#check SymbolicAVLBounds.feasible_iff
#check SymbolicAVLBounds.pivot_exact
#check SymbolicAVLBounds.accepts_exactly

end TightAVLGenerator
