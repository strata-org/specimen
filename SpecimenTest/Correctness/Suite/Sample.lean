import SpecimenTest.Correctness.Suite.BST
import SpecimenTest.Correctness.Suite.STLC
import SpecimenTest.Correctness.Suite.RegExp
import SpecimenTest.Correctness.Suite.Perm
import SpecimenTest.Correctness.Suite.Balanced
import SpecimenTest.Correctness.Suite.Poly

open Plausible

/-- Of `n` seeded runs of `g`, how many return a value, and the first few. It fails if none does, so
a generator that stopped succeeding is noticed; the seed fixes the draws. -/
def sample {α : Type} [Repr α] (name : String) (g : Gen α) (n sz : Nat := 200) (sz' : Nat := 8) : IO Unit := do
  let xs ← Gen.sampleWithSeed n (fun _ => g) sz' 20261216
  let got := xs.toList.filterMap id
  IO.println s!"{name}: {got.length}/{n} {(got.take 3).map fun x => (toString (repr x)).take 80}"
  if got.isEmpty then throw <| IO.userError s!"{name}: no run returned a value"

#eval sample "BST 0 20" (ArbitrarySizedSuchThat.arbitrarySizedST (fun t => Suite.BSTs.BST 0 20 t) 8)
#eval sample "STLC [] Nat→Nat" (ArbitrarySizedSuchThat.arbitrarySizedST
  (fun e => Suite.STLC.typing [] e (.Fun .Nat .Nat)) 8)
#eval sample "RegExp (1|2)*" (ArbitrarySizedSuchThat.arbitrarySizedST
  (fun s => Suite.RegExp.ExpMatch s (.Star (.Union (.Char 1) (.Char 2)))) 8)
#eval sample "Perm [1,2,3]" (ArbitrarySizedSuchThat.arbitrarySizedST
  (fun l => Suite.Perm.Permutation l [1, 2, 3]) 8)
#eval sample "balanced 3" (ArbitrarySizedSuchThat.arbitrarySizedST (fun t => Suite.Balanced.balancedTree 3 t) 8)
#eval sample "Interleaves" (ArbitrarySizedSuchThat.arbitrarySizedST
  (fun zs => Suite.Poly.Interleaves ([1, 2] : List Nat) ['a'] zs) 8)
