import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.ModeProperty
import Specimen.FloorCert
import Specimen.DeriveTotal

/-!
# Deriving a relation's floors

Under `specimen.deriveFloors`, each derived generator worker `W` gets `W.floor : inputs → Nat`, a lower
bound on the least size it can succeed at: over the rules whose input patterns match, the least of one, if the rule
calls the relation again, plus the floors of those calls at their inputs. Only a call on smaller inputs counts (each a variable
bound by the rule's input patterns, or an input passed on): the floor is a recursion on the inputs, linear
in their size, and every other call counts `0`, which keeps it a lower bound. The worker's split then guarantees each call its floor.

Refinements, tried first (the plain floor above is the fallback):
* *Certified.* A rule with a recursive call on inputs that are not smaller is left out of the sum, and a
  `floor_cert` certificate proves that the floor, at that rule's conclusion, is at most the rule's cost plus
  the floors of its calls. This is tried before the refinements below, and a tighter floor results than
  the plain one gives (which counts such a call as 0); if the certificate does not prove, the next candidate is used.
* *Guards.* A rule's leading equation between what its inputs bind (a literal input index, which
  Specimen checks rather than matches: `h = 0`) restricts it as its patterns do, so a leaf rule no
  longer costs `0` at every input.
* *Total premises* (`specimen.preferTotal`). A leading check with a total checker, or a leading
  search whose premise has a total producer (`TotalFor`), over what the inputs bind, restricts the
  rule too: it does not apply where the check fails or the premise has no solution.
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
  /-- A check a total checker decides, required to hold (`true`) or to fail. -/
  | decided (hyp : HypothesisExpr) (holds : Bool)
  /-- A search, for `v`, of a premise with a total producer: some value must satisfy it. -/
  | nonEmpty (v : Name) (ty : Option ConstructorExpr) (hyp : HypothesisExpr)

/-- The premises a floor may read: checks with a total checker, and searches (premise and searched
    variable) with a total producer. -/
structure Known where
  checks : List HypothesisExpr := []
  searches : List (HypothesisExpr × Name) := []

/-- A rule's leading matches (and, with `guards`, equations) on its inputs, with what they bind and
    which of those are smaller than the inputs. A check the floor cannot read is passed over: leaving
    a restriction out keeps the floor a lower bound. -/
def readLeads (guards : Bool) (inputs : List Name) (steps : List ScheduleStep) (known : Known := {}) :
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
      else if guards && known.checks.contains (n, args) && (args.flatMap ctorExprVars).all bound.contains then
        ls := ls.push (.decided (n, args) holds)
    | .Check .. => pure ()
    | .SuchThat [(v, ty)] (.NonRec (n, args)) _ =>
      -- Always the last lead: what follows reads the searched value, which the floor does not fix.
      if guards && known.searches.contains ((n, args), v) &&
          ((args.flatMap ctorExprVars).filter (· != v)).all bound.contains then
        ls := ls.push (.nonEmpty v ty (n, args))
      break
    | _ => break
  return (ls, bound, smaller)

/-- The term a pattern matches. -/
partial def patToCE : Pattern → ConstructorExpr
  | .UnknownPattern u => .Unknown u
  | .CtorPattern c ps => .Ctor c (ps.map patToCE)
  | .LitPattern l => .Lit l

/-- `e` with the variable `x` replaced by `t`. -/
partial def substCE (x : Name) (t : ConstructorExpr) : ConstructorExpr → ConstructorExpr
  | .Unknown u => if u == x then t else .Unknown u
  | .Ctor c as => .Ctor c (as.map (substCE x t))
  | .FuncApp f as => .FuncApp f (as.map (substCE x t))
  | .TyCtor f as => .TyCtor f (as.map (substCE x t))
  | e => e

/-- The recursive calls of a rule: their arguments, at the floor's inputs. -/
def recCalls (steps : List ScheduleStep) : List (List ConstructorExpr) :=
  steps.filterMap fun
    | .Unconstrained _ (.Rec _ args) _ => some args
    | .SuchThat _ (.Rec _ args) _ => some args
    | _ => none

/-- The input positions the floor depends on (see the module docstring), or every position. -/
def relevantInputs (inputs : List Name) (rules : List (List ScheduleStep)) (known : Known := {}) :
    List Nat := Id.run do
  let posOf (v : Name) : Option Nat := inputs.idxOf? v
  let mut rel : List Nat := []
  for steps in rules do
    let (ls, _, _) := readLeads true inputs steps known
    for l in ls do
      let vs := match l with
        | .mtch _ s _ => [s]
        | .guard lhs rhs _ => ctorExprVars lhs ++ ctorExprVars rhs
        | .decided (_, args) _ => args.flatMap ctorExprVars
        | .nonEmpty v _ (_, args) => (args.flatMap ctorExprVars).filter (· != v)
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

/-- The premises of `rules` that have a total checker or producer. Premises of the component's own
    relations (`siblings`) are skipped: the worker calls its sibling for them, not a total producer. -/
def knownPremises (rules : List (List ScheduleStep)) (siblings : List SpecKey) : TermElabM Known := do
  let sib (n : Name) := siblings.any (·.inductiveName == n)
  let mut known : Known := {}
  for steps in rules do
    for st in steps do
      match st with
      | .Check (.NonRec (n, args)) _ =>
        if n != ``Eq && !sib n && !known.checks.contains (n, args) &&
            (← Specimen.hasTotalInstanceAt { inductiveName := n, outputIndices := [], deriveSort := .Checker } args) then
          known := { known with checks := known.checks ++ [(n, args)] }
      | .SuchThat [(v, _)] (.NonRec (n, args)) _ =>
        if let some i := args.idxOf? (.Unknown v) then
          if (args.filter (· == .Unknown v)).length == 1 && !sib n && !known.searches.contains ((n, args), v) &&
              (← Specimen.hasTotalInstanceAt { inductiveName := n, outputIndices := [i], deriveSort := .Enumerator } args) then
            known := { known with searches := known.searches ++ [((n, args), v)] }
      | _ => pure ()
  return known

private def ceTerm (a : ConstructorExpr) : TermElabM (TSyntax `term) := do
  let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
  return stx

/-- A rule left out of the floor, for its certificate: its conclusion's arguments at the floor's
    inputs, its own cost, and its recursive calls' arguments. -/
private structure LeftOut where
  concl : List ConstructorExpr
  cost : Nat
  calls : List (List ConstructorExpr)
  /-- the calls' floors are combined by `max`, not summed (`floorCmd`) -/
  byMax : Bool := false

/-- The theorem `floor_cert` proves for a rule left out: at the rule's conclusion the floor is at most
    its cost plus the floor at each of its calls. Elaborated synchronously, so that a certificate that
    fails to prove fails the candidate as soon as it is elaborated. -/
private def certCmd (floorId certId : Ident) (r : LeftOut) : TermElabM (TSyntax `command) := do
  let lhs ← r.concl.toArray.mapM ceTerm
  let mut rhs : TSyntax `term ← `($(Syntax.mkNumLit (toString r.cost)))
  let mut fs : Array (TSyntax `term) := #[]
  for args in r.calls do
    let as ← args.toArray.mapM ceTerm
    fs := fs.push (← `($floorId $as*))
  if r.byMax && fs.size ≥ 2 then
    let mut m := fs[0]!
    for f in fs[1:] do m ← `(max $m $f)
    rhs ← `($rhs + $m)
  else
    for f in fs do rhs ← `($rhs + $f)
  let vs := ((r.concl ++ r.calls.flatten).flatMap ctorExprVars).eraseDups.toArray.map mkIdent
  -- `∀ {}, …` does not parse: with no variables the statement is bare
  if vs.isEmpty then
    `(command| set_option Elab.async false in
      theorem $certId:ident : $floorId $lhs* ≤ $rhs := by
        intros; floor_cert $floorId:ident)
  else
    `(command| set_option Elab.async false in
      theorem $certId:ident : ∀ {$vs*}, $floorId $lhs* ≤ $rhs := by
        intros; floor_cert $floorId:ident)

/-- The floor's definition, refined (`refined`: guards and relevance) or plain. With `certified`, a
    rule with a recursive call on inputs that are not smaller is left out, and a `floor_cert`
    certificate for its bound is emitted after the definition. -/
def floorCmd (indSched : InductiveSchedule) (w : Name) (inputs : List Name)
    (allBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (refined : Bool)
    (wf : Bool := false) (siblings : List SpecKey := []) (certified : Bool := false) :
    TermElabM (Array (TSyntax `command)) := do
  let key := indSched.key
  let floorId := mkIdent (w ++ `floor)
  let env ← getEnv
  let rules := (indSched.baseSchedules ++ indSched.recSchedules).map (·.2.1)
  let known ← if refined && specimen.preferTotal.get (← getOptions) && specimen.emitTotal.get (← getOptions)
    then knownPremises rules siblings else pure {}
  let rel := (if refined then relevantInputs inputs rules known else List.range inputs.length).mergeSort
  let binders := rel.toArray.filterMap fun j => allBinders[j]?
  let mut costs : Array (TSyntax `term) := #[]
  let mut leftOut : Array LeftOut := #[]
  -- Under `specimen.fundep` rules that start with the same call share it (`fundepSplitSteps`), and it
  -- runs at the whole size, not a part of the split: of such a rule's calls, each takes at most the
  -- size, so the floor takes the greatest of theirs, not the sum. Rules are taken to share when
  -- another rule has the same first call (and the same leading matches and checks).
  let share : Bool := key.deriveSort == .Generator && specimen.fundep.get (← getOptions) &&
    specimen.fundepShare.get (← getOptions) && specimen.emitBasalt.get (← getOptions)
  let leadKey (steps : List ScheduleStep) : Option (List ScheduleStep × ScheduleStep) :=
    let pre := steps.takeWhile fun | .Match .. | .Check .. => true | _ => false
    match steps.drop pre.length with
    | .SuchThat vs src ps :: _ =>
      let σl : List (Name × Name) := vs.zipIdx.map fun ((v, _), i) => (v, Name.mkSimple s!"__fd0_{i}")
      some (pre, Specimen.DeriveTotal.renStep (fun n => (σl.lookup n).getD n) (.SuchThat vs src ps))
    | _ => none
  let leadKeys := rules.map leadKey
  for steps in rules do
    let byMax := share && match leadKey steps with
      | some k => (leadKeys.filter (· == some k)).length ≥ 2
      | none => false
    let (ls, bound, smaller) := readLeads refined inputs steps known
    -- The calls the generator's split sizes: a call a total producer answers takes no size, and a rule
    -- with only such calls is drawn as a base rule, so it costs nothing at the floor either.
    let gen := key.deriveSort == .Generator
    let sized ← steps.foldlM (init := 0) fun acc st => do
      let free ← MExp.totalCallStep key.inductiveName gen st
      return if !free && countSizeConsumingCalls key.inductiveName [st] == 1 then acc + 1 else acc
    let callOk (args : List ConstructorExpr) : Bool :=
      let relArgs := rel.filterMap fun j => args[j]?
      relArgs.all (fun a => (ctorExprVars a).all bound.contains) &&
        relArgs.any (fun a => (ctorExprVars a).any smaller.contains)
    -- Only a rule whose leads are all matches can be left out: its conclusion is then a term in
    -- what those matches bind.
    if certified && (recCalls steps).any (!callOk ·) && ls.all (fun | .mtch .. => true | _ => false) then
      let mut concl : List ConstructorExpr := rel.map fun j => .Unknown (inputs.getD j `x)
      let mut calls := (recCalls steps).map fun args => rel.map fun j => args.getD j (.Unknown inputs[j]!)
      for l in ls do
        if let .mtch _ x p := l then
          concl := concl.map (substCE x (patToCE p))
          calls := calls.map (·.map (substCE x (patToCE p)))
      leftOut := leftOut.push { concl, cost := if sized > 0 then 1 else 0, calls, byMax }
      continue
    let mut cost : TSyntax `term ← if sized > 0 then `(1) else `(0)
    let mut callFloors : Array (TSyntax `term) := #[]
    for args in recCalls steps do
      -- Only a call on smaller inputs counts: its relevant arguments bound by the rule's inputs, one
      -- of them inside a pattern. The floor is then a recursion on the inputs, and a call at the
      -- inputs the rule was called at (a successor rule) counts `0`, which keeps it a lower bound.
      let ok := if refined then callOk args
        else
          let vs := args.filterMap fun | .Unknown u => some u | _ => none
          vs.length == args.length && vs.all bound.contains && vs.any smaller.contains
      unless ok do continue
      let mut argStx : Array (TSyntax `term) := #[]
      for j in rel do
        let a := args.getD j (.Unknown inputs[j]!)
        let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit a) .Generator).run #[]
        argStx := argStx.push stx
      callFloors := callFloors.push (← `($floorId $argStx*))
    if byMax && callFloors.size ≥ 2 then
      let mut m := callFloors[0]!
      for f in callFloors[1:] do m ← `(max $m $f)
      cost ← `($cost + $m)
    else
      for f in callFloors do cost ← `($cost + $f)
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
      | .decided (n, args) holds =>
        let as ← args.toArray.mapM ceTerm
        let h ← `(@$(mkIdent n) $as*)
        body ← if holds then `(if $h then $body else none) else `(if $h then none else $body)
      | .nonEmpty v ty (n, args) =>
        let as ← args.toArray.mapM ceTerm
        let lam ← match ty with
          | some t => `(fun ($(mkIdent v) : $(← ceTerm t)) => @$(mkIdent n) $as*)
          | none => `(fun $(mkIdent v):ident => @$(mkIdent n) $as*)
        body ← `(if Specimen.TotalFor.nonempty (P := $lam) = true then $body else none)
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
  let certCmds ← leftOut.zipIdx.mapM fun (r, i) =>
    certCmd floorId (mkIdent (w ++ `floor ++ Name.mkSimple s!"cert_{i}")) r
  return #[defCmd, ← `(command| def $argsId:ident : List Nat := [$relStx,*])] ++ certCmds

/-- The floor function `w.floor` for the schedule `indSched`, with `w.floorArgs`, the input positions
it takes, as candidates to try in turn (certified, refined, then plain), or `none` where the relation has type
parameters. Its fallback, the constant `0` at every input, is the second component. -/
def floorCmds (indSched : InductiveSchedule) (w : Name) (siblings : List SpecKey := []) :
    TermElabM (Option (Array (Array (TSyntax `command)) × Array (TSyntax `command))) := do
  let key := indSched.key
  let indInfo ← getConstInfoInduct key.inductiveName
  forallTelescopeReducing indInfo.type fun xs _ => do
    let argNames := (List.range xs.size).map fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}")
    let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
    let mut inputs : List Name := []
    for i in [:xs.size] do
      let ty ← inferType xs[i]!
      if ty.isSort then return none
      if key.outputIndices.contains i then continue
      let n := argNames[i]!
      inputs := inputs ++ [n]
      binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
    -- The certified candidate is tried first, and only when it leaves some rule out.
    let certified ← floorCmd indSched w inputs binders true (siblings := siblings) (certified := true)
    let refined ← floorCmd indSched w inputs binders true (siblings := siblings)
    let refinedWF ← floorCmd indSched w inputs binders true (wf := true) (siblings := siblings)
    let plain ← floorCmd indSched w inputs binders false
    let floorId := mkIdent (w ++ `floor)
    let argsId := mkIdent (w ++ `floorArgs)
    let all : Array (TSyntax `term) ← (List.range inputs.length).toArray.mapM fun j =>
      `($(Syntax.mkNumLit (toString j)))
    let fallback := #[← `(command| def $floorId:ident $binders:bracketedBinder* : Nat := 0),
      ← `(command| def $argsId:ident : List Nat := [$all,*])]
    let cands := if certified.size > 2 then #[certified, refined, refinedWF, plain] else #[refined, refinedWF, plain]
    return some (cands, fallback)

end Specimen.DeriveFloors
