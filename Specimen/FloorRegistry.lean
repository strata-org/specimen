import Lean

/-!
# What the generator emitter knows about relations

Commands record facts and choices about relations here, by the relations' own argument positions,
so the emitter can use them for any schedule step that calls the relation, whatever its arity, its
outputs, or which spec of the relation the step calls.

* A *key range* (`derive_key_range`): the relation's argument `keyPos` ranges over an interval fixed
  by the others. Its `KeyRange` instance carries the meaning.
* A *key capacity* (`derive_key_capacity`): a proved bound, whenever the relation holds its key
  interval `[arg loPos, arg hiPos)` holds at least `floor (args at floorPos)` keys.
* A *size floor* (`size_floor`): the size a call to the relation is guaranteed when a rule's size
  budget is split among its calls (`specimen.sizeSplit`). It is a strategy, not a claim: a floor
  that is too high or too low changes how sizes are shared, never what the generator may return.
  So it can be `local` or `scoped`, to compare strategies on one relation.

Key ranges and capacities are proved facts and are always global.
-/

namespace Specimen.FloorRegistry

open Lean

structure RangeEntry where
  rel : Name
  keyPos : Nat
  deriving Inhabited, Repr

structure CapacityEntry where
  rel : Name
  loPos : Nat
  hiPos : Nat
  floor : Name
  floorPos : List Nat
  /-- The theorem `∀ args, rel args → floor (args at floorPos) ≤ Keys.count (arg loPos) (arg hiPos)`. -/
  sound : Name
  deriving Inhabited, Repr

/-- A call to `rel` is guaranteed `floor (args at floorPos)` of a split size budget. -/
structure SizeFloorEntry where
  rel : Name
  floor : Name
  floorPos : List Nat
  deriving Inhabited, Repr

/-- A worker whose floor is a block's fixpoint (`DeriveFloors.fixFloorCmds`): the relation it
generates for, the relation's argument positions its floor reads, and every worker of the block. -/
structure FixFloorEntry where
  worker : Name
  rel : Name
  relPos : List Nat
  block : List Name
  deriving Inhabited, Repr

initialize fixFloorExt : SimplePersistentEnvExtension FixFloorEntry (NameMap FixFloorEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.worker e
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m e => m.insert e.worker e) m) {}
  }

def fixFloor? (env : Environment) (worker : Name) : Option FixFloorEntry :=
  (fixFloorExt.getState env).find? worker

/-- For a block's fixpoint floor `W.floor` (named as written, perhaps relative to the namespace
`ns`), its iterates `W.floorFix`, named the same way: a caller that knows what the floor is compared
with reads the iterate that compares exactly, rather than `W.floor`'s fixed one. -/
def fixIterate? (env : Environment) (ns : Name) (floor : Name) : Option Name :=
  if floor.isStr && floor.getString! == "floor" then
    let fix := floor.getPrefix ++ `floorFix
    if env.contains fix || env.contains (ns ++ fix) then some fix else none
  else none

initialize rangeExt : SimplePersistentEnvExtension RangeEntry (NameMap RangeEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.rel e
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m e => m.insert e.rel e) m) {}
  }

initialize capacityExt : SimplePersistentEnvExtension CapacityEntry (NameMap CapacityEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e => m.insert e.rel e
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m e => m.insert e.rel e) m) {}
  }

initialize sizeFloorExt : ScopedEnvExtension SizeFloorEntry SizeFloorEntry (NameMap SizeFloorEntry) ←
  registerScopedEnvExtension {
    mkInitial := pure {}
    addEntry := fun m e => m.insert e.rel e
    toOLeanEntry := id
    ofOLeanEntry := fun _ e => pure e
  }

def range? (env : Environment) (rel : Name) : Option RangeEntry :=
  (rangeExt.getState env).find? rel

def capacity? (env : Environment) (rel : Name) : Option CapacityEntry :=
  (capacityExt.getState env).find? rel

def sizeFloor? (env : Environment) (rel : Name) : Option SizeFloorEntry :=
  (sizeFloorExt.getState env).find? rel

end Specimen.FloorRegistry
