import Specimen.DeriveRelationSummary
import Specimen.RecursiveSummary

/-!
Compile a constructor summary to an exact recursive decision procedure. This first frontend supports
Nat input arguments, Nat constructor witnesses, and existentially hidden recursive outputs. It bounds
witnesses by the maximum input and PROVES that the bound and decreasing argument preserve the original
relation. The generic recursion theorem itself has no restriction to Nat input states.
-/

open Lean Meta Elab Command Term

namespace Specimen

initialize registerTraceClass `specimen.summary

private partial def maximums (e : Expr) : List Expr :=
  let here := if e.isAppOfArity ``Max.max 4 then [e] else []
  here ++ match e with
    | .app f a => maximums f ++ maximums a
    | _ => []

-- Constructor-equation proofs need to reuse existential witnesses already in the source case.
-- Enumerate those local witnesses explicitly; guessing arbitrary values is neither needed nor sound.
private partial def closeSummary (g : MVarId) (fuel : Nat := 150) : TermElabM Bool :=
  g.withContext do
  if fuel == 0 then return false
  let target ← instantiateMVars (← g.getType)
  if target.isConstOf ``True then
    g.assign (Lean.mkConst ``True.intro)
    return true
  -- Split only logical evidence. Never unfold the source relation recursively.
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if t.isAppOf ``And || t.isAppOf ``Or || t.isAppOf ``Exists then
        let cases ← g.cases d.fvarId
        for c in cases do
          unless ← closeSummary c.mvarId (fuel - 1) do return false
        return true
  if target.isForall then
    let (_, next) ← g.intro1
    return ← closeSummary next (fuel - 1)
  for d in ← getLCtx do
    if ← isDefEq d.type target then
      g.assign d.toExpr
      return true
  let saved ← saveState
  try
    let mut arithmeticGoal := g
    for m in (maximums target).eraseDups do
      let args := m.getAppArgs
      for theoremName in [``le_max_left, ``le_max_right] do
        let fact ← mkAppM theoremName #[args[2]!, args[3]!]
        let next ← arithmeticGoal.assert `bound (← inferType fact) fact
        let (_, next) ← next.intro1
        arithmeticGoal := next
    let rest ← Tactic.run arithmeticGoal (Tactic.evalTactic (← `(tactic| omega)))
    if rest.isEmpty then return true
  catch _ => pure ()
  saved.restore
  if target.isAppOf ``And || target.isAppOf ``Iff then
    let ctor := if target.isAppOf ``Iff then ``Iff.intro else ``And.intro
    let goals ← g.apply (Lean.mkConst ctor)
    for next in goals do
      unless ← closeSummary next (fuel - 1) do return false
    return true
  if target.isAppOf ``Or then
    for ctor in [``Or.inl, ``Or.inr] do
      let saved ← saveState
      try
        let goals ← g.apply (Lean.mkConst ctor)
        let mut ok := true
        for next in goals do
          unless ← closeSummary next (fuel - 1) do ok := false; break
        if ok then return true
      catch _ => pure ()
      saved.restore
    return false
  if target.isAppOfArity ``Exists 2 then
    let domain := target.appFn!.appArg!
    let pred := target.appArg!
    let candidates := (← getLCtx).foldl (fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.toExpr) (#[] : Array Expr)
    for witness in candidates.reverse do
      let saved ← saveState
      if ← isDefEq (← inferType witness) domain then
        let evidence ← mkFreshExprMVar ((mkApp pred witness).headBeta)
        let proof ← mkAppOptM ``Exists.intro #[some domain, some pred, some witness, some evidence]
        g.assign proof
        if ← closeSummary evidence.mvarId! (fuel - 1) then return true
      saved.restore
    return false
  trace[specimen.summary] "unclosed atom:\n{MessageData.ofGoal g}"
  return false

elab "summary_close" : tactic => do
  let g ← Tactic.getMainGoal
  unless ← closeSummary g do
    let unresolved ← getMVars (← instantiateMVars (mkMVar g))
    let details := MessageData.joinSep (unresolved.toList.map MessageData.ofGoal) "\n"
    trace[specimen.summary] "{details}"
    throwError "cannot prove that the witness bounds and decreasing argument preserve the relation"
  Tactic.replaceMainGoal []

theorem checkMemRange (x n : Nat) : List.Mem x (List.range n) ↔ x < n := List.mem_range

private def natList (xs : List Expr) : MetaM Expr := mkListLit (Lean.mkConst ``Nat) xs

/-- Replace projected recursive calls with a callback and bound remaining Nat witnesses. -/
private partial def compileCheckBody (rel : Name) (outputPos : List Nat)
    (callback bound : Expr) (e : Expr) : MetaM Expr := do
  if outputPos.isEmpty && e.getAppFn.isConstOf rel then
    return mkApp callback (← natList e.getAppArgs.toList)
  if e.isAppOfArity ``Exists 2 then
    let projected ← lambdaTelescope e.appArg! fun vs body => do
      if body.getAppFn.isConstOf rel && vs.size == outputPos.length then
        let args := body.getAppArgs
        if outputPos.toArray.zip vs |>.all (fun (p, v) => args[p]! == v) then
          let ins := (Array.range args.size).filterMap fun i =>
            if outputPos.contains i then none else some args[i]!
          if ins.any (fun arg => vs.any (arg.containsFVar ·.fvarId!)) then
            throwError "recursive input depends on an output witness"
          return some (mkApp callback (← natList ins.toList))
      return none
    if let some p := projected then return p
    let fn := e.appArg!
    unless ← isDefEq fn.bindingDomain! (Lean.mkConst ``Nat) do
      throwError "cannot enumerate constructor witness of type {fn.bindingDomain!}; a finite domain adapter is required"
    return ← withLocalDeclD fn.bindingName! fn.bindingDomain! fun x => do
      let body ← compileCheckBody rel outputPos callback bound (fn.bindingBody!.instantiate1 x)
      let range ← mkAppM ``List.range #[← mkAppM ``Nat.succ #[bound]]
      let mem ← mkAppM ``List.Mem #[x, range]
      mkAppM ``Exists #[← mkLambdaFVars #[x] (mkAnd mem body)]
  if e.isAppOfArity ``And 2 then
    return mkAnd (← compileCheckBody rel outputPos callback bound e.appFn!.appArg!)
      (← compileCheckBody rel outputPos callback bound e.appArg!)
  if e.isAppOfArity ``Or 2 then
    return mkOr (← compileCheckBody rel outputPos callback bound e.appFn!.appArg!)
      (← compileCheckBody rel outputPos callback bound e.appArg!)
  if (e.find? (·.isConstOf rel)).isSome then
    throwError "recursive premise is not an existential projection of the selected output positions: {e}"
  return e

syntax (name := deriveRecursiveCheck) "derive_recursive_check " ident " from " ident
  " outputs " "[" num,* "]" " decreasing " num : command

@[command_elab deriveRecursiveCheck]
def elabDeriveRecursiveCheck : CommandElab := fun stx => do
  let `(derive_recursive_check $id:ident from $relId:ident outputs [$outs:num,*] decreasing $rank:num) := stx
    | throwUnsupportedSyntax
  let rel ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo relId
  let name := (← getCurrNamespace) ++ id.getId
  let outputPos := outs.getElems.toList.map (·.getNat)
  let info ← liftTermElabM <| getConstInfoInduct rel
  unless info.all.length == 1 do throwError "mutual recursion needs a shared state adapter"
  -- Discover summaries for nonrecursive premise relations such as Between, without asking the user
  -- to write an arithmetic formula for them. Arithmetic primitives are left to their decision procedures.
  let deps ← liftTermElabM do
    let mut deps : List Name := []
    for ctor in info.ctors do
      let cc := Lean.mkConst ctor (info.levelParams.map mkLevelParam)
      let ds ← forallTelescopeReducing (← inferType cc) fun ys _ => do
        let mut ds : List Name := []
        for y in ys do
          let ty ← inferType y
          if let some n := ty.getAppFn.constName? then
            if n == rel || n == ``Eq || n == ``Nat.le then continue
            if let some (.inductInfo di) := (← getEnv).find? n then
              if !di.isRec then ds := ds ++ [n]
        return ds
      deps := (deps ++ ds).eraseDups
    return deps
  for dep in deps do
    let depId := mkIdent dep
    let summaryId := mkIdent (id.getId ++ `premise ++ dep)
    elabCommand (← `(command| derive_relation_summary $summaryId:ident from $depId:ident outputs []))
  let layerId := mkIdent (id.getId ++ `layer)
  elabCommand (← `(command| derive_relation_summary $layerId:ident from $relId:ident outputs [$outs:num,*]))
  let layerName := name ++ `layer
  let stepName := name ++ `step
  let originalName := name ++ `original
  let (arity, rankIndex) ← liftTermElabM do
    let lc ← getConstInfo (layerName ++ `relation_iff)
    let law := Lean.mkConst lc.name (lc.levelParams.map mkLevelParam)
    let summary ← getConstInfo layerName
    let bodyFn := summary.value!
    forallTelescopeReducing (← inferType bodyFn) fun xs _ => do
      let positions := (List.range (xs.size + outputPos.length)).filter (!outputPos.contains ·)
      let some rankIndex := positions.idxOf? rank.getNat
        | throwError "decreasing position must be an input argument"
      for x in xs do
        unless ← isDefEq (← inferType x) (Lean.mkConst ``Nat) do
          throwError "this frontend currently needs Nat inputs; the generic Problem API supports other state types"
      let inputs := xs.toList
      let bound ← inputs.foldlM (fun a b => mkAppM ``Max.max #[a, b]) (mkNatLit 0)
      let stateTy := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)
      withLocalDeclD `state stateTy fun state => do
        let callbackTy ← mkArrow stateTy (Lean.mkSort .zero)
        withLocalDeclD `previous callbackTy fun callback => do
          let rawBody := (mkAppN bodyFn xs).headBeta
          let step ← compileCheckBody rel outputPos callback bound rawBody
          let getters ← (List.range xs.size).mapM fun j =>
            mkAppM ``List.getD #[state, mkNatLit j, mkNatLit 0]
          let step := step.replaceFVars xs getters.toArray
          let step ← mkLambdaFVars #[state, callback] step
          addAndCompile <| .defnDecl {
            name := stepName, levelParams := [], type := ← inferType step
            value := step, hints := .regular 0, safety := .safe }
          enableRealizationsForConst stepName
          let lawTy ← inferType (mkAppN law xs)
          let p := lawTy.appFn!.appArg!
          let p := p.replaceFVars xs getters.toArray
          let p ← mkLambdaFVars #[state] p
          addDecl <| .defnDecl {
            name := originalName, levelParams := [], type := ← inferType p
            value := p, hints := .regular 0, safety := .safe }
          enableRealizationsForConst originalName
          return (xs.size, rankIndex)
  let problemId := mkIdent (name ++ `problem)
  let problemDecl := mkIdent (id.getId ++ `problem)
  let stepId := mkIdent stepName
  let rankLit := Syntax.mkNumLit (toString rankIndex)
  elabCommand (← `(command| def $problemDecl:ident : RecursiveSummary.Problem (List Nat) where
    rank state := state.getD $rankLit 0
    step := $stepId
    dec state previous dp := by
      letI : DecidablePred previous := dp
      unfold $stepId:ident
      infer_instance))
  let originalId := mkIdent originalName
  let lawId := mkIdent (layerName ++ `relation_iff)
  let equationId := mkIdent (name ++ `equation)
  liftTermElabM do
    let ty ← elabTerm (← `(∀ state : List Nat, $originalId state ↔ ($problemId).step state
      (fun child => ($problemId).rank child < ($problemId).rank state ∧ $originalId child))) none
    let pf ← Term.withoutErrToSorry <| elabTermEnsuringType (← `(by
      intro state
      simp only [$originalId:ident, $problemId:ident, $stepId:ident, checkMemRange,
        List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
      rw [$lawId:ident]
      all_goals summary_close)) ty
    synthesizeSyntheticMVarsNoPostponing
    let pf ← instantiateMVars pf
    let ty ← instantiateMVars ty
    if pf.hasSorry || pf.hasMVar then throwError "recursive equation proof did not close; no checker emitted"
    addDecl <| .thmDecl {
      name := name ++ `equation, levelParams := [], type := ty, value := pf }
    enableRealizationsForConst (name ++ `equation)
  logInfo m!"proved exact recursive equation for {name}"
  -- No checker declaration is emitted until the exact constructor equation is proved.
  let checkId := id
  let args : Array Ident := (Array.range arity).map fun i => mkIdent (Name.mkSimple s!"input{i}")
  let terms : Array (TSyntax `term) := args.map (fun (x : Ident) => ⟨x.raw⟩)
  elabCommand (← `(command| def $checkId:ident ($args:ident* : Nat) : Bool :=
    ($problemId).check [$terms,*]))
  let correctId := mkIdent (id.getId ++ `correct)
  elabCommand (← `(command| theorem $correctId:ident :
    ∀ state, $originalId state ↔ ($problemId).check state = true :=
    RecursiveSummary.Problem.correct $problemId $originalId $equationId))
  let relationId := mkIdent (id.getId ++ `relation_iff)
  let correctRef := mkIdent (name ++ `correct)
  let checkRef := mkIdent name
  elabCommand (← `(command| theorem $relationId:ident ($args:ident* : Nat) :
    $originalId [$terms,*] ↔ $checkRef $terms* = true := $correctRef [$terms,*]))

end Specimen
