-- The SPMF-based correctness development. A root of its own, built alongside `SpecimenTest` but
-- never joined with it: these modules import Mathlib (through Basalt's `SPMF`), and Mathlib's
-- root-level names (`Even`, `BinaryTree`, …) collide with the test suite's own at an import join.

-- The generator interpreter at `SPMF`, soundness and completeness, and the `Ev` generator proved
-- complete through it
-- Soundness and completeness of derived producers, and `worker%`
import Specimen.Correctness
import SpecimenTest.Correctness.DerivedCheckerSoundness
import SpecimenTest.Correctness.WorkerScopeTest
import SpecimenTest.Correctness.WalkBoundsTest
import Specimen.Correctness.GenInterpSPMF
import Specimen.Correctness.LeafSPMF
import Specimen.Correctness.EvGenSPMF
-- Expectations over a generator's successes at `SGen`
import Specimen.Correctness.GenExpectSPMF
-- The derived STLC producers proved sound and complete, directly against the emitted code
-- (each runs its own `derive_mutual`, namespaced so flag-on builds cannot collide)
import SpecimenTest.Correctness.StlcMeasures
import SpecimenTest.Correctness.StlcGeneratorSoundness
import SpecimenTest.Correctness.StlcCompleteness
-- …and the same results through the generic interpreter, bridged to the emitted definitions
import SpecimenTest.Correctness.DerivedGeneratorViaInterp
import SpecimenTest.Correctness.TypingBridge
-- …and the three-valued verdict discipline: an inconclusive premise never becomes a refutation
import SpecimenTest.Correctness.VerdictFidelity
-- The enumeration readings' laws, hosted in `Specimen.Enum`, walked for Basalt's generators, at each
-- reading's choice among branches, and for a derived generator
import Specimen.Enum.Laws
import SpecimenTest.Correctness.EnumLaws
import SpecimenTest.Correctness.EnumBacktrackingTest
import SpecimenTest.Correctness.DerivedEnumLaw
import SpecimenTest.Correctness.DerivedSearchLaw

-- Size as the measure, for two generators in the emitted shape; and the opt-in soundness leaf
import Specimen.Correctness.SizeMeasureExamples
import Specimen.Correctness.WalkSGenSelf
-- Proofs derive_mutual emits (`specimen.emitSound`, `specimen.emitComplete`): the commands' tests (the
-- suite of relations derived with every law proved, `SpecimenTest.Correctness.Suite`, is built
-- module by module, `lakefile.toml`)
import SpecimenTest.Correctness.CheckNegTest
import SpecimenTest.Correctness.CheckSearchTest
import SpecimenTest.Correctness.CheckSoundTest
import SpecimenTest.Correctness.CompleteOfTest
import SpecimenTest.Correctness.CompleteOfTest2
import SpecimenTest.Correctness.CompleteOfTest4
import SpecimenTest.Correctness.EmitSoundTest
import SpecimenTest.Correctness.EmitCompleteUnprovedTest
import SpecimenTest.Correctness.DeferSound.ReplayAgain
import SpecimenTest.Correctness.DeferSound.TotalCheckReplay
import SpecimenTest.Correctness.TotalDecOptLawsTest
import SpecimenTest.Correctness.EmitSoundUnprovedTest
import SpecimenTest.Correctness.FloorCompleteTest
import SpecimenTest.Correctness.FloorMergeTest
import SpecimenTest.Correctness.FloorOfMutualTest
import SpecimenTest.Correctness.FloorOfTest
import SpecimenTest.Correctness.FloorProofs
import SpecimenTest.Correctness.FloorTest
import SpecimenTest.Correctness.SearchFindsTest
import SpecimenTest.Correctness.SearchPolyTest
import SpecimenTest.Correctness.SizeSplitTest
import SpecimenTest.Correctness.SoundDecideTest
import SpecimenTest.Correctness.SoundPolyTest
