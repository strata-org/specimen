import Specimen.DeriveConstrainedProducer
import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.LazyList
import Specimen.TheoremChecker
import Plausible.DeriveShrinkable

open Lean Elab Term Meta
open Idents Schedules MExp
open Plausible

/-! # Shrinking for `specimen_test`

Compiles the two shrink-side functions emitted alongside a theorem checker:

* `shrinkCandidates` — raw candidate tuples with delayed, conclusive per-predicate checks.
  The test loop records every inspected candidate and chooses a smaller surviving counterexample.
* `shrinkDiag` — the same walk, but recording which hypothesis rejected each candidate, for
  the shrink-tree display in the infoview.

Both build breadth-capped `LazyList`s so the consumer forces only the candidates it uses.
-/

namespace Specimen.Tactic

/-- `e` with each variable a `Match` step decomposed replaced, transitively, by its pattern. -/
private partial def resolveCE (σ : List (Name × ConstructorExpr)) : ConstructorExpr → ConstructorExpr
  | .Unknown x => match σ.lookup x with
    | some t => resolveCE σ t
    | none => .Unknown x
  | .Ctor n args => .Ctor n (args.map (resolveCE σ))
  | .FuncApp n args => .FuncApp n (args.map (resolveCE σ))
  | .TyCtor n args => .TyCtor n (args.map (resolveCE σ))
  | e => e

/-- The schedule restated over the proposition's own variables, which are all a shrinker has.

    A hypothesis with a constructor in an argument, `R (a :: m)`, is scheduled as a draw of a fresh
    variable, `R va_m`, followed by a `Match` of `va_m` against `a :: m`. A candidate shrink binds
    only `a` and `m`, so each fresh variable a `Match` decomposed is replaced by its pattern, giving
    back `R (a :: m)`. A `SuchThat` step's outputs become the proposition's variables they resolve
    to, which is what groups them for shrinking together.

    `none` when some check still mentions a variable that is not the proposition's (a `Match` on one
    of its own variables binds new ones): the caller then emits no shrinks rather than code that
    does not elaborate. -/
def resolveForShrinking (steps : List ScheduleStep) (sort : ScheduleSort) (varNames : List Name) :
    Option (List ScheduleStep × ScheduleSort) := do
  let σ : List (Name × ConstructorExpr) := steps.filterMap fun
    | .Match _ x pat => if varNames.contains x then none else some (x, constructorExprOfPattern pat)
    | _ => none
  let hyp (h : HypothesisExpr) : HypothesisExpr := (h.1, h.2.map (resolveCE σ))
  let src : Source → Source
    | .NonRec h => .NonRec (hyp h)
    | s => s
  let own (h : HypothesisExpr) : Bool :=
    h.2.all fun a => (Schedules.varsInConstructorExpr a).all varNames.contains
  let mut out : Array ScheduleStep := #[]
  for step in steps do
    match step with
    | .SuchThat vs s ps =>
      let outs := vs.flatMap fun (v, ty) =>
        if varNames.contains v then [(v, ty)]
        else (Schedules.varsInConstructorExpr (resolveCE σ (.Unknown v))).filter varNames.contains
          |>.map (·, none)
      let s := src s
      if let .NonRec h := s then if !own h then none
      out := out.push (.SuchThat outs s ps)
    | .Check s pol =>
      let s := src s
      if let .NonRec h := s then if !own h then none
      out := out.push (.Check s pol)
    | st => out := out.push st
  let sort ← match sort with
    | .TheoremSchedule c tc => if own (hyp c) then some (.TheoremSchedule (hyp c) tc) else none
    | s => some s
  return (out.toList, sort)

/-- Compile bounded, interleaved proposals, including coordinated changes across variables
    connected by separate premises. Every proposal carries a delayed assessment so merely forcing
    the lazy stream never performs an unrecorded predicate check. -/
def compileShrinkCandidatesDef (steps : List ScheduleStep) (sort : ScheduleSort)
    (defName : Name) (varNames : List Name) (varTypes : List Expr) (breadth : Nat)
    : TermElabM (TSyntax `command) := do
  -- Restated over the proposition's variables; where that fails, no candidate is accepted (the
  -- empty schedule's conclusion check passes), so the counterexample is reported unshrunk.
  let (steps, sort) := (resolveForShrinking steps sort varNames).getD ([], .CheckerSchedule)
  let breadthLit := Syntax.mkNumLit (toString breadth)
  let varTypeSyntaxes ← varTypes.mapM (fun ty => PrettyPrinter.delab ty)
  let tupleType ← match varTypeSyntaxes with
    | [] => `(Unit)
    | [t] => pure t
    | _ =>
      let rec buildProdType : List (TSyntax `term) → TermElabM (TSyntax `term)
        | [] => `(Unit)
        | [t] => pure t
        | t :: rest => do let r ← buildProdType rest; `($t × $r)
      buildProdType varTypeSyntaxes

  -- Build projection syntax for variable i from the tuple
  let mkProj (tupleIdent : TSyntax `term) (i : Nat) : TermElabM (TSyntax `term) := do
    if varNames.length == 1 then pure tupleIdent
    else if i == 0 then `(($tupleIdent).1)
    else
      let mut e := tupleIdent
      for _ in [:i - 1] do e ← `(($e).2)
      if i == varNames.length - 1 then `(($e).2)
      else `(($e).2.1)

  -- Build a tuple expression from individual variable idents
  let mkTupleFromIdents (idents : Array (TSyntax `term)) : TermElabM (TSyntax `term) := do
    match idents.toList with
    | [] => `(())
    | [x] => pure x
    | _ =>
      let rec go : List (TSyntax `term) → TermElabM (TSyntax `term)
        | [] => `(())
        | [x] => pure x
        | x :: rest => do let r ← go rest; `(($x, $r))
      go idents.toList

  -- Collect DecOpt check expressions from the schedule steps (SuchThat and Check)
  -- Uses MExp → mexpToTSyntax to handle implicit args correctly (e.g. HAdd.hAdd)
  let fuelMExp : MExp := .MId `specimen_fuel

  let mut checkExprs : Array (TSyntax `term × String) := #[]
  for step in steps do
    match step with
    | .SuchThat _varsTys src _ps =>
      match src with
      | .NonRec hypExpr =>
        let chk := decOptChecker (hypothesisExprToMExp hypExpr) fuelMExp
        let (stx, _) ← (mexpToTSyntax chk .Checker).run #[]
        checkExprs := checkExprs.push (stx, ppHypothesisExpr hypExpr)
      | _ => pure ()
    | .Check src polarity =>
      match src with
      | .NonRec hypExpr =>
        let baseChk := decOptChecker (hypothesisExprToMExp hypExpr) fuelMExp
        let chk := if polarity then baseChk
          else .MApp .allowImplicit (.MConst ``DecOpt.negOpt) [baseChk]
        let (stx, _) ← (mexpToTSyntax chk .Checker).run #[]
        checkExprs := checkExprs.push (stx, (if polarity then "" else "¬") ++ ppHypothesisExpr hypExpr)
      | _ => pure ()
    | _ => pure ()

  -- Build the conclusion check (must still fail for the shrink to be a valid counterexample)
  let conclusionCheckExpr ← match sort with
    | .TheoremSchedule conclusion _ =>
      let chk := decOptChecker (hypothesisExprToMExp conclusion) fuelMExp
      let (stx, _) ← (mexpToTSyntax chk .Checker).run #[]
      pure stx
    | _ => `(Except.error (Plausible.GenError.genError "unresolved shrink schedule"))

  -- Build shrink candidates with coarse-to-fine ordering:
  -- 1. All-at-once (zip all shrink lists for jointly-constrained groups)
  -- 2. Pairs (zip each pair of shrink lists within groups)
  -- 3. Singles (each variable independently)
  -- All streams are interleaved fairly.
  let tupleIdent := mkIdent `specimen_tup

  -- Track which variables are produced by multi-output SuchThat steps
  let mut suchThatGroups : Array (Array Nat) := #[]
  for step in steps do
    match step with
    | .SuchThat varsTys _ _ =>
      let groupVarNames := varsTys.map Prod.fst
      let mut group : Array Nat := #[]
      for gv in groupVarNames do
        let mut idx : Nat := 0
        for vn in varNames do
          if vn == gv then
            group := group.push idx
          idx := idx + 1
      if group.size > 1 then
        suchThatGroups := suchThatGroups.push group
    | _ => pure ()

  -- Give each proposed tuple a delayed, explicit assessment.
  let mkCandidate (change : String) : TermElabM (TSyntax `term) := do
    let rebuiltIdent := mkIdent `specimen_rebuilt
    let label := Syntax.mkStrLit change
    let checks ← checkExprs.mapM fun (e, label) => do
      let label := Syntax.mkStrLit label
      `( ($label, fun (_ : Unit) => $e) )
    let assessment ← `(Specimen.assessShrink [$checks,*] (fun _ => $conclusionCheckExpr))
    let mut body ← `(@Specimen.ShrinkCandidate.mk $tupleType $rebuiltIdent $label ⟨fun _ => $assessment⟩)
    for j in (List.range varNames.length).reverse do
      let varIdent := mkIdent varNames[j]!
      let projJ ← mkProj rebuiltIdent j
      body ← `(let $varIdent := $projJ; $body)
    pure body

  -- A lazy, breadth-capped shrink list for the variable at index `i`.
  let cappedShrink (i : Nat) : TermElabM (TSyntax `term) := do
    let proj ← mkProj tupleIdent i
    `(LazyList.fromList ((Shrinkable.shrink $proj).take $breadthLit))

  -- Hypothesis-connected variables must sometimes change together even when they were
  -- produced by different schedule steps (R x y followed by R y z connects x,y,z).
  let mut connected : Array (Array Nat) := #[]
  for step in steps do
    let source? := match step with
      | .SuchThat _ s _ => some s
      | .Check s _ => some s
      | _ => none
    let some (.NonRec (_, args)) := source? | continue
    let names := args.flatMap Schedules.varsInConstructorExpr
    let group := (List.range varNames.length).filter (fun i => names.contains varNames[i]!) |>.toArray
    if group.size < 2 then continue
    let mut merged := group
    let mut rest := #[]
    for old in connected do
      if old.any merged.contains then
        for i in old do
          if !merged.contains i then merged := merged.push i
      else rest := rest.push old
    connected := rest.push merged

  -- Cheap coordinated candidates precede the Cartesian search: take the same ordinal
  -- shrink of every member of a connected component. This strips shared contexts in
  -- related terms without searching an exponentially large product first.
  let mut alignedExprs : Array (TSyntax `term) := #[]
  for group in connected do
    let idx := mkIdent `specimen_aligned_index
    let ids := (List.range group.size).map fun k => mkIdent (Name.mkSimple s!"specimen_aligned_{k}")
    let lists := (List.range group.size).map fun k => mkIdent (Name.mkSimple s!"specimen_shrink_list_{k}")
    let mut parts : Array (TSyntax `term) := #[]
    for j in [:varNames.length] do
      if group.contains j then parts := parts.push ids[group.toList.findIdx (· == j)]!
      else parts := parts.push (← mkProj tupleIdent j)
    let tuple ← mkTupleFromIdents parts
    let mut candidate ← `(some $tuple)
    for k in (List.range group.size).reverse do
      let list := lists[k]!
      let id := ids[k]!
      candidate ← `(($list[$idx]?).bind (fun $id => $candidate))
    let mut stream ← `(LazyList.fromList ((List.range $breadthLit).filterMap (fun $idx => $candidate)))
    for k in (List.range group.size).reverse do
      let list := lists[k]!
      let proj ← mkProj tupleIdent group[k]!
      stream ← `(let $list := (Shrinkable.shrink $proj).take $breadthLit; $stream)
    let rebuiltIdent := mkIdent `specimen_rebuilt
    let checkBody ← mkCandidate ("aligned: " ++ String.intercalate ", " (group.toList.map (fun i => varNames[i]!.toString)))
    alignedExprs := alignedExprs.push (← `(LazyList.mapLazyList (fun $rebuiltIdent => $checkBody) $stream))

  -- Tier 1: All-at-once for each SuchThat group (lazy cartesian product of all shrink lists)
  let mut tier1Exprs : Array (TSyntax `term) := #[]
  for group in suchThatGroups do
    if group.size < 2 then continue
    let mut candidateIdents : Array Lean.Ident := #[]
    for k in [:group.size] do
      candidateIdents := candidateIdents.push (mkIdent (Name.mkSimple s!"specimen_all_{k}"))
    let mut rebuiltParts : Array (TSyntax `term) := #[]
    for j in [:varNames.length] do
      let gPos := group.toList.findIdx (· == j)
      if group.contains j then
        rebuiltParts := rebuiltParts.push candidateIdents[gPos]!
      else
        rebuiltParts := rebuiltParts.push (← mkProj tupleIdent j)
    let rebuiltTuple ← mkTupleFromIdents rebuiltParts
    -- Build nested lazy bind from inside out; innermost yields a singleton
    let mut cartesian ← `(LazyList.pureLazyList $rebuiltTuple)
    for k in (List.range group.size).reverse do
      let cIdent := candidateIdents[k]!
      let base ← cappedShrink group[k]!
      cartesian ← `(LazyList.bindLazyList $base (fun $(cIdent) => $cartesian))
    let entryIdent := mkIdent `specimen_cart_e
    let rebuiltIdent := mkIdent `specimen_rebuilt
    let checkBody ← mkCandidate ("joint: " ++ String.intercalate ", " (group.toList.map (fun i => varNames[i]!.toString)))
    let filterExpr ← `(LazyList.mapLazyList (fun $(entryIdent) =>
      let $(rebuiltIdent) := $(entryIdent)
      $checkBody) $cartesian)
    tier1Exprs := tier1Exprs.push filterExpr

  -- Tier 2: Pairs for each SuchThat group (lazy cartesian product of each pair)
  let mut tier2Exprs : Array (TSyntax `term) := #[]
  for group in suchThatGroups do
    for gi in [:group.size] do
      for gj in [gi+1:group.size] do
        let idxI := group[gi]!
        let idxJ := group[gj]!
        let ciIdent := mkIdent (Name.mkSimple s!"specimen_pi_{idxI}")
        let cjIdent := mkIdent (Name.mkSimple s!"specimen_pj_{idxJ}")
        let mut rebuiltParts : Array (TSyntax `term) := #[]
        for j in [:varNames.length] do
          if j == idxI then rebuiltParts := rebuiltParts.push ciIdent
          else if j == idxJ then rebuiltParts := rebuiltParts.push cjIdent
          else rebuiltParts := rebuiltParts.push (← mkProj tupleIdent j)
        let rebuiltTuple ← mkTupleFromIdents rebuiltParts
        let baseI ← cappedShrink idxI
        let baseJ ← cappedShrink idxJ
        let cartesian ← `(LazyList.bindLazyList $baseI (fun $(ciIdent) =>
          LazyList.mapLazyList (fun $(cjIdent) => $rebuiltTuple) $baseJ))
        let entryIdent := mkIdent `specimen_pair_e
        let rebuiltIdent := mkIdent `specimen_rebuilt
        let checkBody ← mkCandidate s!"pair: {varNames[idxI]!}, {varNames[idxJ]!}"
        let filterExpr ← `(LazyList.mapLazyList (fun $(entryIdent) =>
          let $(rebuiltIdent) := $(entryIdent)
          $checkBody) $cartesian)
        tier2Exprs := tier2Exprs.push filterExpr

  -- Tier 3: Singles (each variable independently)
  let mut tier3Exprs : Array (TSyntax `term) := #[]
  for i in [:varNames.length] do
    let candidateIdent := mkIdent (Name.mkSimple s!"specimen_c_{i}")
    let mut rebuiltParts : Array (TSyntax `term) := #[]
    for j in [:varNames.length] do
      if j == i then rebuiltParts := rebuiltParts.push candidateIdent
      else rebuiltParts := rebuiltParts.push (← mkProj tupleIdent j)
    let rebuiltTuple ← mkTupleFromIdents rebuiltParts
    let base ← cappedShrink i
    let rebuiltIdent := mkIdent `specimen_rebuilt
    let checkBody ← mkCandidate s!"single: {varNames[i]!}"
    let mapped ← `(LazyList.mapLazyList (fun $(candidateIdent) => $rebuiltTuple) $base)
    let filterExpr ← `(LazyList.mapLazyList (fun $(rebuiltIdent) => $checkBody) $mapped)
    tier3Exprs := tier3Exprs.push filterExpr

  -- Fairly interleave proposal families so a Cartesian stream cannot starve singles.
  let allStreams := alignedExprs ++ tier1Exprs ++ tier2Exprs ++ tier3Exprs
  let rootCandidate ← mkCandidate "root"
  let rebuiltIdent := mkIdent `specimen_rebuilt
  let rootExpr ← `(let $rebuiltIdent := $tupleIdent; $rootCandidate)
  let fullBody ← `(LazyList.lcons $rootExpr ⟨fun _ =>
    LazyList.roundRobinConcat (LazyList.fromList [$allStreams,*])⟩)

  let defIdent := mkIdent defName
  let tupleBinderIdent := mkIdent `specimen_tup
  let fuelBinderIdent := mkIdent `specimen_fuel
  let retType ← `(LazyList (Specimen.ShrinkCandidate $tupleType))
  `(private def $defIdent ($tupleBinderIdent : $tupleType) ($fuelBinderIdent : Nat) : $retType :=
    $fullBody)

/-- Compiles a `shrinkDiag` function that returns diagnostic info for each shrink attempt.
    Returns: `TupleType → Nat → List (String × String × String)` where each entry is
    `(varName, reprOfShrunkValue, outcome)`. Outcome is one of:
    - "accepted" (valid shrink)
    - "hyp: <hypothesis> failed" (which hypothesis rejected it)
    - "conclusion passed" (conclusion no longer fails — not a counterexample) -/
def compileShrinkDiagDef (steps : List ScheduleStep) (sort : ScheduleSort)
    (defName : Name) (varNames : List Name) (varTypes : List Expr) (breadth : Nat)
    : TermElabM (TSyntax `command) := do
  -- Restated over the proposition's variables; where that fails, no candidate is accepted (the
  -- empty schedule's conclusion check passes), so the counterexample is reported unshrunk.
  let (steps, sort) := (resolveForShrinking steps sort varNames).getD ([], .CheckerSchedule)
  let breadthLit := Syntax.mkNumLit (toString breadth)
  let varTypeSyntaxes ← varTypes.mapM (fun ty => PrettyPrinter.delab ty)
  let tupleType ← match varTypeSyntaxes with
    | [] => `(Unit)
    | [t] => pure t
    | _ =>
      let rec buildProdType : List (TSyntax `term) → TermElabM (TSyntax `term)
        | [] => `(Unit)
        | [t] => pure t
        | t :: rest => do let r ← buildProdType rest; `($t × $r)
      buildProdType varTypeSyntaxes

  let mkProj (tupleIdent : TSyntax `term) (i : Nat) : TermElabM (TSyntax `term) := do
    if varNames.length == 1 then pure tupleIdent
    else if i == 0 then `(($tupleIdent).1)
    else
      let mut e := tupleIdent
      for _ in [:i - 1] do e ← `(($e).2)
      if i == varNames.length - 1 then `(($e).2)
      else `(($e).2.1)

  let mkTupleFromIdents (idents : Array (TSyntax `term)) : TermElabM (TSyntax `term) := do
    match idents.toList with
    | [] => `(())
    | [x] => pure x
    | _ =>
      let rec go : List (TSyntax `term) → TermElabM (TSyntax `term)
        | [] => `(())
        | [x] => pure x
        | x :: rest => do let r ← go rest; `(($x, $r))
      go idents.toList

  let fuelMExp : MExp := .MId `specimen_fuel

  -- Collect check expressions AND their human-readable labels
  let mut checkExprsAndLabels : Array (TSyntax `term × String) := #[]
  for step in steps do
    match step with
    | .SuchThat _varsTys src _ps =>
      match src with
      | .NonRec hypExpr =>
        let chk := decOptChecker (hypothesisExprToMExp hypExpr) fuelMExp
        let (stx, _) ← (mexpToTSyntax chk .Checker).run #[]
        checkExprsAndLabels := checkExprsAndLabels.push (stx, ppHypothesisExpr hypExpr)
      | _ => pure ()
    | .Check src polarity =>
      match src with
      | .NonRec hypExpr =>
        let baseChk := decOptChecker (hypothesisExprToMExp hypExpr) fuelMExp
        let chk := if polarity then baseChk
          else .MApp .allowImplicit (.MConst ``DecOpt.negOpt) [baseChk]
        let (stx, _) ← (mexpToTSyntax chk .Checker).run #[]
        let label := if polarity then ppHypothesisExpr hypExpr else s!"¬{ppHypothesisExpr hypExpr}"
        checkExprsAndLabels := checkExprsAndLabels.push (stx, label)
      | _ => pure ()
    | _ => pure ()

  let conclusionLabel := match sort with
    | .TheoremSchedule conclusion _ => ppHypothesisExpr conclusion
    | _ => "conclusion"

  let conclusionCheckExpr ← match sort with
    | .TheoremSchedule conclusion _ =>
      let chk := decOptChecker (hypothesisExprToMExp conclusion) fuelMExp
      let (stx, _) ← (mexpToTSyntax chk .Checker).run #[]
      pure stx
    | _ => `(Except.ok true)

  -- For each variable position, for each shrink candidate, determine the outcome:
  -- Walk checks in order, return the label of the first failing one, or "conclusion passed",
  -- or "accepted"
  let tupleIdent := mkIdent `specimen_tup
  let mut allDiagExprs : Array (TSyntax `term) := #[]
  for i in [:varNames.length] do
    let projI ← mkProj tupleIdent i
    -- Lazy, breadth-capped shrink candidates (mirrors validShrinks' singles tier)
    let shrinkCandidates ← `(LazyList.fromList ((Shrinkable.shrink $projI).take $breadthLit))
    let candidateIdent := mkIdent (Name.mkSimple s!"specimen_c_{i}")
    let mut rebuiltParts : Array (TSyntax `term) := #[]
    for j in [:varNames.length] do
      if j == i then
        rebuiltParts := rebuiltParts.push candidateIdent
      else
        rebuiltParts := rebuiltParts.push (← mkProj tupleIdent j)
    let rebuiltTuple ← mkTupleFromIdents rebuiltParts
    let rebuiltIdent := mkIdent `specimen_rebuilt

    -- Build the diagnostic body: check each hypothesis in order, short-circuit with label
    let conclusionLabelLit := Syntax.mkStrLit s!"conclusion {conclusionLabel} passed"
    let mut diagBody ← `(match ($conclusionCheckExpr) with
      | .ok true => $conclusionLabelLit
      | .ok false => "accepted"
      | .error _ => "conclusion inconclusive")
    for (checkExpr, label) in checkExprsAndLabels.reverse do
      let labelLit := Syntax.mkStrLit s!"hyp: {label} failed"
      let unknownLit := Syntax.mkStrLit s!"hyp: {label} inconclusive"
      diagBody ← `(match ($checkExpr) with
        | .ok true => $diagBody
        | .ok false => $labelLit
        | .error _ => $unknownLit)

    -- Wrap with let bindings for variable names from the rebuilt tuple
    let mut letBody ← `($diagBody)
    for j in (List.range varNames.length).reverse do
      let varIdent := mkIdent varNames[j]!
      let projJ ← mkProj rebuiltIdent j
      letBody ← `(let $(varIdent) := $projJ; $letBody)

    let varNameLit := Syntax.mkStrLit varNames[i]!.toString
    let diagExpr ← `(LazyList.mapLazyList (fun $(candidateIdent) =>
      let $(rebuiltIdent) := $rebuiltTuple
      let outcome := $letBody
      ($varNameLit, reprStr $(candidateIdent), outcome)) $shrinkCandidates)
    allDiagExprs := allDiagExprs.push diagExpr

  let fullBody ← match allDiagExprs.toList with
    | [] => `((LazyList.lnil : LazyList (String × String × String)))
    | x :: rest => rest.foldlM (fun acc e => `(LazyList.append $acc $e)) x

  let defIdent := mkIdent defName
  let tupleBinderIdent := mkIdent `specimen_tup
  let fuelBinderIdent := mkIdent `specimen_fuel
  let retType ← `(LazyList (String × String × String))
  `(private def $defIdent ($tupleBinderIdent : $tupleType) ($fuelBinderIdent : Nat) : $retType :=
    $fullBody)

end Specimen.Tactic
