import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.FloorRegistry

/-!
# Deriving a relation's floors

Under `specimen.deriveFloors`, each derived generator worker `W` gets `W.floor : inputs → Nat`, a lower
bound on the least size it can succeed at: over the rules whose input patterns match, the least of one, if the rule
calls the relation again, plus the floors of those calls at their inputs. Only a call on smaller inputs counts (each a variable
bound by the rule's input patterns, or an input passed on): the floor is a recursion on the inputs, linear
in their size, and every other call counts `0`, which keeps it a lower bound. The worker's split then guarantees each call its floor.

Where a block has calls this drops (into a sibling, or not on smaller inputs), the block's floors
are a least fixpoint instead; see `fixFloorCmds` below.

Two refinements, tried first (the plain floor above is the fallback):
* *Guards.* A rule's leading equation between what its inputs bind (a literal input index, which
  Specimen checks rather than matches: `h = 0`) restricts it as its patterns do, so a leaf rule no
  longer costs `0` at every input.
* *Relevance.* The floor depends only on some of its inputs: those a rule matches or guards on, and,
  transitively, those passed to such a position of a recursive call. A call counts when the arguments
  at those positions are bound; the others, perhaps values the rule drew, are irrelevant, and the
  floor is called there at its own inputs. So `BST lo k h l`, with `k` drawn, counts by `h`.
-/

open Lean Meta Elab Term

namespace Specimen.DeriveFloors

open Schedules MExp

/-- The variables a constructor expression mentions. -/
partial def ctorExprVars : ConstructorExpr → List Name
  | .Unknown u => [u]
  | .Ctor _ args | .FuncApp _ args | .TyCtor _ args => args.flatMap ctorExprVars
  | _ => []

/-- A rule's leading step, as its floor reads it: a match on what is bound, or an equation between
    what is bound, required to hold (`true`) or to fail. -/
inductive Lead where
  | mtch (explicit : Explicit) (scrutinee : Name) (pattern : Pattern)
  | guard (lhs rhs : ConstructorExpr) (holds : Bool)

/-- A rule's leading matches (and, with `guards`, equations) on its inputs, with what they bind and
    which of those are smaller than the inputs. A check the floor cannot read is passed over: leaving
    a restriction out keeps the floor a lower bound. -/
def readLeads (guards : Bool) (inputs : List Name) (steps : List ScheduleStep) :
    Array Lead × List Name × List Name := Id.run do
  let mut bound := inputs
  let mut smaller : List Name := []
  let mut ls : Array Lead := #[]
  for step in steps do
    match step with
    | .Match explicit scrutinee pattern =>
      unless bound.contains scrutinee do break
      ls := ls.push (.mtch explicit scrutinee pattern)
      bound := bound ++ patternVars pattern
      smaller := smaller ++ patternVars pattern
    | .Check (.NonRec (n, args)) holds =>
      if guards && n == ``Eq && args.length ≥ 2 then
        let lhs := args[args.length - 2]!
        let rhs := args[args.length - 1]!
        if (ctorExprVars lhs ++ ctorExprVars rhs).all bound.contains then
          ls := ls.push (.guard lhs rhs holds)
    | .Check .. => pure ()
    | _ => break
  return (ls, bound, smaller)

/-- The recursive calls of a rule: their arguments, at the floor's inputs. -/
def recCalls (steps : List ScheduleStep) : List (List ConstructorExpr) :=
  steps.filterMap fun
    | .Unconstrained _ (.Rec _ args) _ => some args
    | .SuchThat _ (.Rec _ args) _ => some args
    | _ => none

/-- The input positions the floor depends on (see the module docstring), or every position. -/
def relevantInputs (inputs : List Name) (rules : List (List ScheduleStep)) : List Nat := Id.run do
  let posOf (v : Name) : Option Nat := inputs.idxOf? v
  let mut rel : List Nat := []
  for steps in rules do
    let (ls, _, _) := readLeads true inputs steps
    for l in ls do
      let vs := match l with
        | .mtch _ s _ => [s]
        | .guard lhs rhs _ => ctorExprVars lhs ++ ctorExprVars rhs
      for v in vs do
        if let some i := posOf v then
          unless rel.contains i do rel := rel ++ [i]
  -- what a recursive call takes at a relevant position, transitively
  let mut changed := true
  while changed do
    changed := false
    for steps in rules do
      for args in recCalls steps do
        for j in rel do
          for v in ctorExprVars (args.getD j (.Lit (.natVal 0))) do
            if let some i := posOf v then
              unless rel.contains i do
                rel := rel ++ [i]; changed := true
  return rel

/-- The floor's definition, refined (`refined`: guards and relevance) or plain. -/
def floorCmd (indSched : InductiveSchedule) (w : Name) (inputs : List Name)
    (allBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (refined : Bool)
    (wf : Bool := false) (inputPositions : List Nat := []) : TermElabM (Array (TSyntax `command)) := do
  let key := indSched.key
  let floorId := mkIdent (w ++ `floor)
  let env ← getEnv
  let rules := (indSched.baseSchedules ++ indSched.recSchedules).map (·.2.1)
  let rel := (if refined then relevantInputs inputs rules else List.range inputs.length).mergeSort
  let binders := rel.toArray.filterMap fun j => allBinders[j]?
  let mut costs : Array (TSyntax `term) := #[]
  for steps in rules do
    let (ls, bound, smaller) := readLeads refined inputs steps
    let sized := countSizeConsumingCalls key.inductiveName steps
    let mut cost : TSyntax `term ← if sized > 0 then `(1) else `(0)
    for args in recCalls steps do
      -- Only a call on smaller inputs counts: its relevant arguments bound by the rule's inputs, one
      -- of them inside a pattern. The floor is then a recursion on the inputs, and a call at the
      -- inputs the rule was called at (a successor rule) counts `0`, which keeps it a lower bound.
      let relArgs := rel.filterMap fun j => args[j]?
      let ok := if refined then
          relArgs.all (fun a => (ctorExprVars a).all bound.contains) &&
          relArgs.any (fun a => (ctorExprVars a).any smaller.contains)
        else
          let vs := args.filterMap fun | .Unknown u => some u | _ => none
          vs.length == args.length && vs.all bound.contains && vs.any smaller.contains
      unless ok do continue
      let mut argStx : Array (TSyntax `term) := #[]
      for j in rel do
        let a := args.getD j (.Unknown inputs[j]!)
        let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
        argStx := argStx.push stx
      cost ← `($cost + $floorId $argStx*)
    let mut body : TSyntax `term ← `(some $cost)
    for l in ls.reverse do
      match l with
      | .mtch explicit scrutinee pattern =>
        let lhs ← compilePattern explicit pattern
        body ← if irrefutableErased env pattern then
            `(match $(mkIdent scrutinee):ident with | $lhs => $body)
          else
            `(match $(mkIdent scrutinee):ident with | $lhs => $body | _ => none)
      | .guard lhs rhs holds =>
        let (l, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit lhs) .Generator).run #[]
        let (r, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit rhs) .Generator).run #[]
        body ← if holds then `(if $l = $r then $body else none) else `(if $l = $r then none else $body)
    costs := costs.push body
  -- Named, not quoted: `minFloor` is not imported here, so a quoted reference would not resolve.
  let minFloor := mkIdent (Name.mkStr3 "Specimen" "SizeSplit" "minFloor")
  let argsId := mkIdent (w ++ `floorArgs)
  let relStx : Array (TSyntax `term) ← rel.toArray.mapM fun j => `($(Syntax.mkNumLit (toString j)))
  let relIds : Array Ident := rel.toArray.filterMap fun j => inputs[j]?.map mkIdent
  -- Well-founded recursion on the relevant inputs (`wf`), where Lean cannot state the structural
  -- recursion's equations (several matches on one input, say).
  let defCmd ← if wf && !relIds.isEmpty then
      let mut measure : TSyntax `term ← `($(relIds.back!))
      for x in relIds.pop.reverse do measure ← `(($x, $measure))
      `(command| def $floorId:ident $binders:bracketedBinder* : Nat := $minFloor [$costs,*]
          termination_by $measure:term)
    else `(command| def $floorId:ident $binders:bracketedBinder* : Nat := $minFloor [$costs,*])
  -- The same positions as arguments of the relation, for consumers that read the relation's
  -- arguments rather than the worker's inputs (`derive_key_capacity`).
  let relArgsId := mkIdent (w ++ `floorRelArgs)
  let relPosStx : Array (TSyntax `term) := rel.toArray.map fun j =>
    Syntax.mkNumLit (toString (inputPositions.getD j j))
  return #[defCmd, ← `(command| def $argsId:ident : List Nat := [$relStx,*]),
    ← `(command| def $relArgsId:ident : List Nat := [$relPosStx,*])]

/-- The floor function `w.floor` for the schedule `indSched`, with `w.floorArgs`, the input positions
it takes, as candidates to try in turn (refined, then plain), or `none` where the relation has type
parameters. Its fallback, the constant `0` at every input, is the second component. -/
def floorCmds (indSched : InductiveSchedule) (w : Name) :
    TermElabM (Option (Array (Array (TSyntax `command)) × Array (TSyntax `command))) := do
  let key := indSched.key
  let indInfo ← getConstInfoInduct key.inductiveName
  forallTelescopeReducing indInfo.type fun xs _ => do
    let argNames := (List.range xs.size).map fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}")
    let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
    let mut inputs : List Name := []
    let mut positions : List Nat := []
    for i in [:xs.size] do
      let ty ← inferType xs[i]!
      if ty.isSort then return none
      if key.outputIndices.contains i then continue
      let n := argNames[i]!
      inputs := inputs ++ [n]
      positions := positions ++ [i]
      binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
    let refined ← floorCmd indSched w inputs binders true (inputPositions := positions)
    let refinedWF ← floorCmd indSched w inputs binders true (wf := true) (inputPositions := positions)
    let plain ← floorCmd indSched w inputs binders false (inputPositions := positions)
    let floorId := mkIdent (w ++ `floor)
    let argsId := mkIdent (w ++ `floorArgs)
    let all : Array (TSyntax `term) ← (List.range inputs.length).toArray.mapM fun j =>
      `($(Syntax.mkNumLit (toString j)))
    let relArgsId := mkIdent (w ++ `floorRelArgs)
    let allRel : Array (TSyntax `term) := positions.toArray.map fun i => Syntax.mkNumLit (toString i)
    let fallback := #[← `(command| def $floorId:ident $binders:bracketedBinder* : Nat := 0),
      ← `(command| def $argsId:ident : List Nat := [$all,*]),
      ← `(command| def $relArgsId:ident : List Nat := [$allRel,*])]
    return some (#[refined, refinedWF, plain], fallback)

/-! ## Floors of a block, as a least fixpoint

The floors above are one structural recursion per worker, so a call counts only on smaller inputs of
the same worker. A call into a sibling of a mutual block, or at the inputs the rule was called at,
counts `0`. For red-black trees, whose red rule calls the black-rooted spec at the same black height,
that leaves the floor `1` from height 1 on.

`fixFloorCmds` instead takes the floor equations of the whole block, every call counting:

  `floor_i ins = min over the rules of i matching ins (cost + Σ floor_j (call's inputs))`

and computes their least solution by iteration from `0`: `W.floorFix k` is the `k`th iterate, where
each call reads the previous one. The recursion is on `k`, so no call needs smaller inputs, and every
iterate is a lower bound of the least solution, so any number of iterations is sound.

Each rule calling into the block costs at least one, so iterate `k` lies between `min f k` and `f`,
for the least solution `f`. Generation therefore reads the iterate past whatever it compares the floor with
(`MExp`: a split of `size'` reads `size' + 1`, a key cut `Cut.fuelBelow`/`Cut.fuelAbove`) and decides
exactly as `f` would, with no depth limit. `W.floor ins := W.floorFix F ins`, with `F` =
`specimen.floorFuel`, is for reading the floor directly.

Which inputs a floor reads is computed for the block together: a position a rule matches or guards on,
and every position whose argument feeds a relevant position of a callee, sibling or self. A call
counts when its arguments at the callee's relevant positions are bound by the rule's inputs; one
that reads a drawn value, such as a search tree's pivot, counts `0`.
-/

/-- One worker of a block, as the fixpoint floors read it. -/
structure FixWorker where
  name : Name
  key : SpecKey
  inputs : List Name
  positions : List Nat
  binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  /-- Each rule's steps, calls into the block's siblings as `MutRec`. -/
  rules : List (List ScheduleStep)
  deriving Inhabited

/-- The calls of a rule into the block: callee index and the callee's inputs. -/
def blockCalls (self : Nat) (names : Array Name) (steps : List ScheduleStep) :
    List (Nat × List ConstructorExpr) :=
  steps.filterMap fun
    | .Unconstrained _ (.Rec _ args) _ | .SuchThat _ (.Rec _ args) _ => some (self, args)
    | .Unconstrained _ (.MutRec f args) _ | .SuchThat _ (.MutRec f args) _ =>
      (names.idxOf? f).map (·, args)
    | _ => none

/-- The block's workers, or `none` where a relation has type parameters. -/
def fixWorkers (block : Array (InductiveSchedule × Name))
    (siblings : List (Name × List Nat × Name × DeriveSort)) : TermElabM (Option (Array FixWorker)) := do
  let mut out := #[]
  for (indSched, w) in block do
    let key := indSched.key
    let indInfo ← getConstInfoInduct key.inductiveName
    let some fw ← forallTelescopeReducing indInfo.type fun xs _ => do
        let argNames := (List.range xs.size).map fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}")
        let mut binders := #[]
        let mut inputs := []
        let mut positions := []
        for i in [:xs.size] do
          let ty ← inferType xs[i]!
          if ty.isSort then return none
          if key.outputIndices.contains i then continue
          let n := argNames[i]!
          inputs := inputs ++ [n]
          positions := positions ++ [i]
          binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
        let rules := (indSched.baseSchedules ++ indSched.recSchedules).map fun r =>
          rewriteMutualCalls r.2.1 siblings
        return some { name := w, key, inputs, positions, binders, rules : FixWorker }
      | return none
    out := out.push fw
  return some out

/-- Whether the structural floors would drop a call of the block that the fixpoint counts: a call
into a sibling, or a self-call on arguments that mention variables, none of them smaller than the
rule's inputs (a rule at the inputs it was called at, say). A self-call on constant arguments only
(`HasTy t .nat`) keeps the structural floor: it is exact too, and `W.floor` reads it directly rather
than through an iteration. -/
def needsFix (ws : Array FixWorker) : Bool :=
  let names := ws.map (·.name)
  ws.toList.zipIdx.any fun (fw, i) => fw.rules.any fun steps =>
    let (_, _, smaller) := readLeads true fw.inputs steps
    (blockCalls i names steps).any fun (j, args) =>
      let vars := args.flatMap ctorExprVars
      j != i || (!vars.isEmpty && !vars.any smaller.contains)

/-- The positions each worker's floor reads, computed for the block together. -/
def blockRelevance (ws : Array FixWorker) : Array (List Nat) := Id.run do
  let names := ws.map (·.name)
  let mut rel : Array (List Nat) := ws.map fun fw => Id.run do
    let mut r : List Nat := []
    for steps in fw.rules do
      let (ls, _, _) := readLeads true fw.inputs steps
      for l in ls do
        let vs := match l with
          | .mtch _ sc _ => [sc]
          | .guard lhs rhs _ => ctorExprVars lhs ++ ctorExprVars rhs
        for v in vs do
          if let some q := fw.inputs.idxOf? v then
            unless r.contains q do r := r ++ [q]
    return r
  let mut changed := true
  while changed do
    changed := false
    for i in [:ws.size] do
      let fw := ws[i]!
      for steps in fw.rules do
        for (j, args) in blockCalls i names steps do
          for p in rel[j]! do
            for v in ctorExprVars (args.getD p (.Lit (.natVal 0))) do
              if let some q := fw.inputs.idxOf? v then
                unless rel[i]!.contains q do
                  rel := rel.modify i (· ++ [q]); changed := true
  return rel.map (·.mergeSort)

/-- The block's fixpoint floors (see above): one `mutual` block of `floorFix`, then each worker's
`floor`, `floorArgs` and `floorRelArgs`. -/
def fixFloorCmds (ws : Array FixWorker) (fuel : Nat) : TermElabM (Array (TSyntax `command)) := do
  let env ← getEnv
  let names := ws.map (·.name)
  let rel := blockRelevance ws
  let minFloor := mkIdent (Name.mkStr3 "Specimen" "SizeSplit" "minFloor")
  let k := mkIdent `__floorFuel
  let k' := mkIdent `__floorFuel'
  let mut defs : Array (TSyntax `command) := #[]
  let mut after : Array (TSyntax `command) := #[]
  for i in [:ws.size] do
    let fw := ws[i]!
    let fixId := mkIdent (fw.name ++ `floorFix)
    let binders := rel[i]!.toArray.filterMap (fw.binders[·]?)
    let mut costs : Array (TSyntax `term) := #[]
    for steps in fw.rules do
      let (ls, bound, _) := readLeads true fw.inputs steps
      let sized := countSizeConsumingCalls fw.key.inductiveName steps
      let mut cost : TSyntax `term ← if sized > 0 then `(1) else `(0)
      for (j, args) in blockCalls i names steps do
        let relArgs := rel[j]!.filterMap (args[·]?)
        unless relArgs.length == rel[j]!.length do continue
        unless relArgs.all (fun a => (ctorExprVars a).all bound.contains) do continue
        let mut argStx : Array (TSyntax `term) := #[]
        for a in relArgs do
          let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
          argStx := argStx.push stx
        let callee := mkIdent (names[j]! ++ `floorFix)
        cost ← `($cost + $callee $k' $argStx*)
      let mut body : TSyntax `term ← `(some $cost)
      for l in ls.reverse do
        match l with
        | .mtch explicit scrutinee pattern =>
          let lhs ← compilePattern explicit pattern
          body ← if irrefutableErased env pattern then
              `(match $(mkIdent scrutinee):ident with | $lhs => $body)
            else
              `(match $(mkIdent scrutinee):ident with | $lhs => $body | _ => none)
        | .guard lhs rhs holds =>
          let (l, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit lhs) .Generator).run #[]
          let (r, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit rhs) .Generator).run #[]
          body ← if holds then `(if $l = $r then $body else none) else `(if $l = $r then none else $body)
      costs := costs.push body
    defs := defs.push (← `(command|
      def $fixId:ident ($k : Nat) $binders:bracketedBinder* : Nat :=
        match $k:ident with
        | 0 => 0
        | $k' + 1 => $minFloor [$costs,*]))
    let floorId := mkIdent (fw.name ++ `floor)
    let relIds : Array Ident := rel[i]!.toArray.filterMap fun j => fw.inputs[j]?.map mkIdent
    let fuelLit := Syntax.mkNumLit (toString fuel)
    after := after.push (← `(command| def $floorId:ident $binders:bracketedBinder* : Nat := $fixId $fuelLit $relIds*))
    let argsId := mkIdent (fw.name ++ `floorArgs)
    let relStx : Array (TSyntax `term) := rel[i]!.toArray.map fun j => Syntax.mkNumLit (toString j)
    after := after.push (← `(command| def $argsId:ident : List Nat := [$relStx,*]))
    let relArgsId := mkIdent (fw.name ++ `floorRelArgs)
    let relPosStx : Array (TSyntax `term) := rel[i]!.toArray.map fun j =>
      Syntax.mkNumLit (toString (fw.positions.getD j j))
    after := after.push (← `(command| def $relArgsId:ident : List Nat := [$relPosStx,*]))
  let block ← if defs.size == 1 then pure defs[0]! else `(command| mutual $defs* end)
  return #[block] ++ after

/-- What the registry records of a block's fixpoint floors (`FloorRegistry.FixFloorEntry`). -/
def fixFloorEntries (ws : Array FixWorker) : Array FloorRegistry.FixFloorEntry :=
  let rel := blockRelevance ws
  let block := (ws.map (·.name)).toList
  ws.toList.zipIdx.toArray.map fun (fw, i) =>
    { worker := fw.name, rel := fw.key.inductiveName, block,
      relPos := rel[i]!.map fun j => fw.positions.getD j j }

end Specimen.DeriveFloors
