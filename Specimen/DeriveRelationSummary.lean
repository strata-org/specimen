import Specimen.SummaryTransfers
import Aesop

/-!
`derive_relation_summary name from R outputs [i, ...]` reads R's constructors. It existentially
hides the designated output positions, forms the alternatives described by the constructors, and
normalizes the result. `name.relation_iff` certifies the result against R, not a user-written formula.
Recursive premises remain unless an independently proved transfer law can summarize them.
-/

open Lean Meta Elab Command Term

namespace Specimen

private def existsFVars (xs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut body := body
  for x in xs.reverse do body ← mkAppM ``Exists #[← mkLambdaFVars #[x] body]
  return body

syntax (name := deriveRelationSummary) "derive_relation_summary " ident " from " ident
  " outputs " "[" num,* "]" : command

@[command_elab deriveRelationSummary]
def elabDeriveRelationSummary : CommandElab := fun stx => do
  let `(derive_relation_summary $id:ident from $relId:ident outputs [$outs:num,*]) := stx
    | throwUnsupportedSyntax
  let rel ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo relId
  let info ← liftTermElabM <| getConstInfoInduct rel
  let positions := outs.getElems.toList.map (·.getNat)
  if positions.eraseDups.length != positions.length then throwError "duplicate output index"
  let name := (← getCurrNamespace) ++ id.getId
  let (expansion, originalFn, statement) ← liftTermElabM do
    let rc := Lean.mkConst rel (info.levelParams.map mkLevelParam)
    forallTelescopeReducing (← inferType rc) fun xs result => do
      unless result.isProp do throwError "expected a Prop-valued inductive relation"
      if positions.any (· ≥ xs.size) then throwError "output index is out of range"
      let inputs := (Array.range xs.size).filterMap fun i =>
        if positions.contains i then none else some xs[i]!
      let outputVars := positions.toArray.map (xs[·]!)
      let mut alternatives : Array Expr := #[]
      let fixedCount := ((List.range info.numParams).takeWhile fun i => !positions.contains i).length
      for ctor in info.ctors do
        let cc := Lean.mkConst ctor rc.constLevels!
        let cc := mkAppN cc (xs.extract 0 fixedCount)
        let branch ← forallTelescopeReducing (← inferType cc) fun ys conclusion => do
          let args := conclusion.getAppArgs
          let mut condition := Lean.mkConst ``True
          for i in (List.range xs.size).reverse do
            if i < fixedCount || positions.contains i then continue
            let eq ← mkEq xs[i]! args[i]!
            condition := mkAnd eq condition
          existsFVars ys condition
        alternatives := alternatives.push branch
      let body := alternatives.foldr mkOr (Lean.mkConst ``False)
      let original ← existsFVars outputVars (mkAppN rc xs)
      let statement ← mkForallFVars inputs (← mkAppM ``Iff #[original, body])
      return (← mkLambdaFVars inputs body, ← mkLambdaFVars inputs original, statement)
  -- Give proof search a direct existential witness for each constructor. This avoids guessing
  -- an output value before choosing which constructor builds it.
  let mut witnesses : Array Ident := #[]
  for ctor in info.ctors do
    let wn := name ++ `witness ++ ctor
    liftTermElabM do
      let ci ← getConstInfo ctor
      let cc := Lean.mkConst ctor (ci.levelParams.map mkLevelParam)
      let (ty, val) ← forallTelescopeReducing (← inferType cc) fun ys conclusion => do
        let args := conclusion.getAppArgs
        let inputArgs := (Array.range args.size).filterMap fun i =>
          if positions.contains i then none else some args[i]!
        let goal := (mkAppN originalFn inputArgs).headBeta
        let rec pack (goal : Expr) (ps : List Nat) : MetaM Expr := do
          match ps with
          | [] => pure (mkAppN cc ys)
          | p :: rest =>
            let goal ← whnf goal
            let pred := goal.appArg!
            let sub ← pack ((mkApp pred args[p]!).headBeta) rest
            mkAppOptM ``Exists.intro #[none, some pred, some args[p]!, some sub]
        let val ← pack goal positions
        return (← mkForallFVars ys goal, ← mkLambdaFVars ys val)
      addDecl <| .thmDecl {
        name := wn
        levelParams := (collectLevelParams {} ty).params.toList, type := ty, value := val }
      enableRealizationsForConst wn
    witnesses := witnesses.push (mkIdent wn)
  let proof ← liftTermElabM do
    let mut unpack ← `(tactic| skip)
    for _ in positions do
      unpack ← `(tactic| ($unpack:tactic; obtain ⟨_, h⟩ := h))
    let additions := String.join (witnesses.toList.map fun w =>
      s!" (add unsafe apply [{w.getId}])")
    let back : TSyntax `tactic ← match Parser.runParserCategory (← getEnv) `tactic
        s!"aesop{additions}" with
      | .ok stx => pure ⟨stx⟩
      | .error e => throwError "{e}"
    let tactic ← `(by
      intros
      constructor
      · intro h
        $unpack:tactic
        cases h <;> aesop
      · intro h
        $back:tactic)
    let proof ← Term.withoutErrToSorry <| elabTermEnsuringType tactic statement
    synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasMVar || proof.hasSorry then throwError "constructor equivalence proof did not close"
    pure proof
  -- The first theorem checks that extraction itself agrees with the inductive definition.
  liftTermElabM do
    addDecl <| .thmDecl {
      name := name ++ `constructors_iff
      levelParams := (collectLevelParams {} statement).params.toList
      type := statement, value := proof }
    enableRealizationsForConst (name ++ `constructors_iff)
  liftTermElabM <| emitDiscoveredSummary name expansion
  -- Compose extraction with simplification, so users get one theorem about the original relation.
  liftTermElabM do
    let ci ← getConstInfo (name ++ `constructors_iff)
    let ei ← getConstInfo (name ++ `exact)
    let ctorLaw := Lean.mkConst ci.name (ci.levelParams.map mkLevelParam)
    let exactLaw := Lean.mkConst ei.name (ei.levelParams.map mkLevelParam)
    let (ty, value) ← forallTelescope (← inferType ctorLaw) fun xs _ => do
      let law ← mkAppM ``Iff.trans #[mkAppN ctorLaw xs, mkAppN exactLaw xs]
      return (← mkForallFVars xs (← inferType law), ← mkLambdaFVars xs law)
    let ty ← instantiateMVars ty
    let value ← instantiateMVars value
    addDecl <| .thmDecl {
      name := name ++ `relation_iff
      levelParams := (collectLevelParams {} ty).params.toList, type := ty, value }
    enableRealizationsForConst (name ++ `relation_iff)
  let recursive := match (← liftTermElabM <| getConstInfo name).value? with
    | none => false
    | some value => (value.find? fun e => info.all.any e.isConstOf).isSome
  if recursive then
    logInfo m!"{name} still contains recursive premises; this is a one-step equation, not a closed feasibility test"
  else
    -- Later relations can reuse the proved summary without a separately written transfer formula.
    let lawId := mkIdent (name ++ `relation_iff)
    elabCommand (← `(command| attribute [summary_rule] $lawId:ident))

end Specimen
