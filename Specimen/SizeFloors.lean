import Specimen.FloorRegistry

/-!
# `size_floor`: how much of a split size budget a relation's calls are guaranteed

Under `specimen.sizeSplit`, a rule shares its size budget among its calls to the relations being
derived. Each call is first given its floor, then the rest is split uniformly. Without a registered
floor a call gets the floor Specimen derives for the worker it calls (`specimen.deriveFloors`), or
nothing.

```lean
size_floor RB using rbNeed reading [3]
local size_floor AVL using needAVL reading [0, 1, 2]
```

`reading` names the arguments of the relation `f` takes, in order, by the relation's own positions.
So one registration serves every call to the relation, from any spec of it in any mutual block:
self-recursive calls and calls between siblings alike. A call that does not have one of those
arguments as an input (it is an output of that call), or has not bound it when the split is drawn,
gets floor `0` from the registration.

A floor is a strategy, not a claim, so nothing is proved: it changes how sizes are shared, never
what the generator may return. `local` and `scoped` limit it as for attributes, for comparing
strategies on one relation.
-/

open Lean Meta Elab Command Term

namespace Specimen

syntax (name := sizeFloorCmd) Lean.Parser.Term.attrKind "size_floor " ident " using " ident
  &" reading" " [" num,* "]" : command

@[command_elab sizeFloorCmd]
def elabSizeFloor : CommandElab := fun stx => do
  let `($kind:attrKind size_floor $relId:ident using $fId:ident reading [$ps,*]) := stx
    | throwUnsupportedSyntax
  let rel ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo relId
  let f ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo fId
  let floorPos := ps.getElems.toList.map (·.getNat)
  -- `f` must take exactly those arguments of the relation, in order, and return a `Nat`.
  liftTermElabM do
    let rc ← mkConstWithFreshMVarLevels rel
    let fc ← mkConstWithFreshMVarLevels f
    forallTelescopeReducing (← inferType rc) fun xs _ => do
      let args ← floorPos.toArray.mapM fun p => do
        let some x := xs[p]? | throwError "{rel} has no argument {p}"
        pure x
      let app := mkAppN fc args
      let ty ← try inferType app catch _ =>
        throwError "{f} does not take arguments {floorPos} of {rel}"
      unless ← isDefEq (← whnf ty) (mkConst ``Nat) do
        throwError "{f} at arguments {floorPos} of {rel} has type{indentExpr ty}\nnot `Nat`"
      check app
  let kind ← liftMacroM <| toAttributeKind kind
  FloorRegistry.sizeFloorExt.add { rel, floor := f, floorPos } kind

end Specimen
