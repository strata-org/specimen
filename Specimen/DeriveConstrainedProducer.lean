import Lean.Expr
import Lean.LocalContext

import Specimen.UnificationMonad
import Specimen.Schedules
import Specimen.WorkerRegistry
import Specimen.DeriveSchedules
import Specimen.MExp
import Specimen.MakeConstrainedProducerInstance
import Plausible.DeriveArbitrary
import Specimen.TSyntaxCombinators
import Specimen.PatternCoverage
import Specimen.Rejections
import Specimen.Utils
import Specimen.Debug
import Specimen.Fundep
import Specimen.DeriveFloors
import Specimen.DeriveTotal
import Specimen.ScoringInversion
import Plausible.Arbitrary

import Lean.Elab.Command
import ProofWidgets.Component.HtmlDisplay

import Lean.Meta.Basic

open Lean Elab Command Meta Term Parser
open Idents Schedules ProofWidgets


----------------------------------------------------------------------------------------------------------------------------------
-- Adapted from "Generating Good Generators for Inductive Relations" (POPL '18) & "Testing Theorems, Fully Automatically" (2025)
-- as well as the QuickChick source code
-- https://github.com/QuickChick/QuickChick/blob/internal-rewrite/plugin/newGenericLib.ml
-- https://github.com/QuickChick/QuickChick/blob/internal-rewrite/plugin/newUnifyQC.ml.cppo
----------------------------------------------------------------------------------------------------------------------------------

/-- Creates the initial constraint map where all inputs are `Fixed`, while the outputs & all universally-quantified variables are `Undef`.
    - `forAllVariables` is a list of (variable name, variable type) pairs -/
def mkInitialUnknownMap (inputNames: List Name)
  (outputNamesTypes : List (Name × Expr))
  (forAllVariables : List (Name × Expr)) : UnknownMap :=
  let inputConstraints := inputNames.map (fun n => (n, .Fixed))
  let outputConstraints := outputNamesTypes.map (fun (n, ty) => (n, .Undef ty))
  let filteredForAllVariables := forAllVariables.filter (fun (x, _) => x ∉ inputNames)
  let forAllVarsConstraints := (fun (x, ty) => (x, .Undef ty)) <$> filteredForAllVariables
  Std.HashMap.ofList $ inputConstraints ++ outputConstraints ++ forAllVarsConstraints

/-- Creates the initial `UnifyState` for a producer, with the `UnifyState` corresponding to a constructor of an inductive relation.
    The arguments to this function are:
    - `inputNames`: the names of all inputs to the producer
    - `outputNamesTypes`: names & types of the outputs (variables to be produced)
    - `forAllVariables`: the names & types for universally-quantified variables in the constructor's type
    - `hypotheses`: the hypotheses for the constructor (represented as a constructor name applied to some list of arguments) -/
def mkProducerInitialUnifyState (inputNames : List Name)
  (outputNamesTypes : List (Name × Expr))
  (forAllVariables : List (Name × Expr))
  (hypotheses : List (Name × List ConstructorExpr)) : UnifyState :=
  let outputNames := outputNamesTypes.map Prod.fst
  let outputTypes := outputNamesTypes.map Prod.snd
  let forAllVarNames := Prod.fst <$> forAllVariables
  let constraints := mkInitialUnknownMap inputNames outputNamesTypes forAllVariables
  let unknowns := Std.HashSet.ofList (outputNames ++ inputNames ++ forAllVarNames)
  { constraints := constraints
    equalities := ∅
    patterns := []
    unknowns := unknowns
    outputNames := outputNames
    outputTypes := outputTypes
    inputNames := inputNames
    hypotheses := hypotheses }

/-- Creates the initial `UnifyState` for a checker, with the `UnifyState` corresponding to a constructor of an inductive relation.
    The arguments to this function are:
    - `inputNames`: the names of all inputs to the producer
    - `forAllVariables`: the names & types for universally-quantified variables in the constructor's type
    - `hypotheses`: the hypotheses for the constructor (represented as a constructor name applied to some list of arguments)

    Note that this function is the same as `mkProducerInitialUnifyState`, except it doesn't take in the name & type of the output variable,
    since checkers don't need to produce values (they just need to return an `Option Bool`). -/
def mkCheckerInitialUnifyState (inputNames : List Name)
  (forAllVariables : List (Name × Expr))
  (hypotheses : List (Name × List ConstructorExpr)) : UnifyState :=
  let forAllVarNames := Prod.fst <$> forAllVariables
  let inputConstraints := inputNames.zip (List.replicate inputNames.length .Fixed)
  let filteredForAllVariables := forAllVariables.filter (fun (x, _) => x ∉ inputNames)
  let forAllVarsConstraints := (fun (x, ty) => (x, .Undef ty)) <$> filteredForAllVariables
  let constraints := Std.HashMap.ofList $ inputConstraints ++ forAllVarsConstraints
  let unknowns := Std.HashSet.ofList (inputNames ++ forAllVarNames)
  { emptyUnifyState with
    constraints := constraints
    unknowns := unknowns
    inputNames := inputNames
    hypotheses := hypotheses
  }

/-- Converts a expression `e` to a *constructor expression* `C r1 … rn`,
    where `C` is a constructor and the `ri` are arguments,
    returning `some (C, #[r1, …, rn])`
    - If `e` is not an application, this function returns `none`  -/
def convertToCtorExpr (e : Expr) : MetaM (Option (Name × Array Expr)) :=
  if e.isConst then
    -- Nullary constructors are identified by name
    return some (e.constName!, #[])
  else if e.isApp then do
    -- Constructors with arguments
    let (ctorName, args) := e.getAppFnArgs
    let mut actualArgs := #[]
    for arg in args do
      -- Figure out whether `argType` is `Type u` for some universe `u`
      let argType ← inferType arg
      -- If `argType` is `Type u` or `Sort u`, then we know `arg` itself must be a type
      -- (i.e. it is part of an explicit type application), so we can omit it from `actualArgs`
      if argType.isSort then
        continue
      else if argType.isApp then
        -- Handle case where `argType` is a typeclass instance
        -- (e.g. `LT Nat` is supplied as an argument to `<`)
        -- Typeclass instance arguments which are explicit type applications
        -- can be omitted from `actualArgs`
        let (typeCtorName, _) := argType.getAppFnArgs
        let env ← getEnv
        if Lean.isClass env typeCtorName then
          continue
        else
          actualArgs := actualArgs.push arg
      else
        actualArgs := actualArgs.push arg
    return some (ctorName, actualArgs)
  else
    return none


/-- Takes an unknown `u`, and finds the `Range` `r` that corresponds to
    `u` in the `constraints` map.

    However, there are 3 conditions in which we generate a fresh unknown `u'`
    and update the `constraints` map with the binding `u' ↦ Unknown u`:

    1. `u` isn't present in the `constraints` map (i.e. no such `r` exists)
    2. `r = .Fixed`
    3. `r = .Undef τ` for some type τ
    (We need to hand latter two conditions are )

    We need to handle conditions (2) and (3) because the top-level ranges
    passed to `UnifyM.unify` cannot be `Fixed` or `Undef`, as stipulated
    in the QuickChick codebase / the Generating Good Generators paper. -/
def processCorrespondingRange (u : Unknown) : UnifyM Range :=
  UnifyM.withConstraints $ fun k =>
    match k[u]? with
    | some .Fixed | some (.Undef _) | none => do
      let u' ← UnifyM.registerFreshUnknown
      UnifyM.update u' (.Unknown u)
      return .Unknown u'
    | some r => return r

/-- Converts an `Expr` to a `Range`, using the `LocalContext` to find the user-facing names
    corresponding to `FVarId`s -/
partial def convertExprToRangeInCurrentContext (e : Expr) : UnifyM Range := do
  match (← convertToCtorExpr e) with
  | some (f, args) => do
    let argRanges ← args.toList.mapM convertExprToRangeInCurrentContext
    return (Range.Ctor f argRanges)
  | none =>
    if e.isFVar then do
      let localCtx ← getLCtx
      match localCtx.findFVar? e with
      | some localDecl =>
        let u := localDecl.userName
        return (.Unknown u)
      | none =>
        let namesInContext := (fun e => getUserNameInContext! localCtx e.fvarId!) <$> localCtx.getFVars
        throwError m!"{e} missing from LocalContext, which only contains {namesInContext}"
    else
      match e with
      | .const u _ => return (.Unknown u)
      | .lit literal => return .Lit literal
      | _ => throwError m!"Cannot convert expression {e} to Range"

/-- Converts a hypothesis (reprented as a `TSyntax term`) to a `Range` -/
partial def convertHypothesisTermToRange (term : TSyntax `term) : UnifyM Range := do
  match term with
  | `($ctor:ident $args:term*) => do
    let argRanges ← Array.toList <$> args.mapM convertHypothesisTermToRange
    return (.Ctor ctor.getId argRanges)
  | `($ctor:ident) =>
    -- Use `getConstInfo` to determine if the identifier is a variable name or
    -- a nullary constructor of an inductive type
    let name := ctor.getId
    let constInfo ← getConstInfo name
    if constInfo.isCtor then
      return (Range.Ctor name [])
    else if constInfo.isDefinition then
      throwError m!"Cannot convert definition {term} to a Range"
    else /- TODO: Does this case need to exist? -/
      return (.Unknown name)
  | _ => throwError m!"unable to convert {term} to a Range"

/-- Converts a `Pattern` to a `TSyntax term` -/
partial def convertPatternToTerm (pattern : Pattern) : MetaM (TSyntax `term) :=
  match pattern with
  | .UnknownPattern name => return (mkIdent name)
  | .CtorPattern ctorName args => do
    let ctorIdent := mkIdent ctorName
    let argSyntaxes ← args.mapM convertPatternToTerm
    argSyntaxes.foldlM (fun acc arg => `($acc $arg)) ctorIdent
  | .LitPattern l => mkLiteral l


/-- Converts a `Range` to a `ConstructorExpr`
    (helper function used by `convertRangeToCtorAppForm`) -/
partial def convertRangeToConstructorExpr (r : Range) : UnifyM ConstructorExpr :=
  match r with
  | .Unknown u => return (.Unknown u)
  | .Ctor ctorName args => do
    let updatedArgs ← args.mapM convertRangeToConstructorExpr
    return (.Ctor ctorName updatedArgs)
  | .Lit l =>
    return .Lit l
  | _ => throwError m!"Unable to convert {r} to a constructor expression"

/-- Converts a `Range` that is either an `Unknown` or `Ctor` to
    a term in *constructor application form*, represented as a pair of type `(Name × List ConstructorExpr)`
    (constructor name applied to zero or more arguments which may themselves be `ConstructorExpr`s) -/
def convertRangeToCtorAppForm (r : Range) : UnifyM (Name × List ConstructorExpr) :=
  match r with
  | Range.Unknown u => return (u, [])
  | Range.Ctor c rs => do
    let args ← rs.mapM convertRangeToConstructorExpr
    return (c, args)
  | _ => throwError m!"Unable to convert {r} to a constructor expression"

/-- Given a `conclusion` to a constructor, a list of `outputVars` and a `deriveSort`,
    figures out the appropriate `ScheduleSort`.

    - The `returnOption` boolean argument is used to determine
      whether producers should return their results wrapped in an `Option` or not.

    - The `ctorNameOpt` argument is an (optional) constructor name for the produced value
      + This is `none` for checkers/theorem schedules as they don't produce constructor applications like generators/enumerators.
    - Note: callers should supply `none` as the `ctorNameOpt` argument if `deriveSort := .Theorem`  or `.Checker` -/
def getScheduleSort (conclusion : HypothesisExpr)
  (outputVars : List Unknown)
  (ctorNameOpt : Option Name)
  (deriveSort : DeriveSort) (returnOption : Bool) : UnifyM ScheduleSort :=
  match deriveSort with
  | .Checker => return .CheckerSchedule
  | .Theorem => return (.TheoremSchedule conclusion (typeClassUsed := true))
  | _ => do
    let outputValues ← outputVars.mapM UnifyM.evaluateUnknown
    let producerSort := convertDeriveSortToProducerSort deriveSort
    let conclusion ← do
      if returnOption then
        pure outputValues
      else
        let ctorName ← Option.getDM ctorNameOpt
          (throwError "No constructor name given for Non-theorem schedule")
        pure [ConstructorExpr.Ctor ctorName outputValues]
    return .ProducerSchedule producerSort conclusion


/-- `rewriteFunctionCallsInConclusion hypotheses conclusion inductiveRelationName` does the following:
    1. Checks if the `conclusion` contains a function call where the function is *not* the same as the `inductiveRelationName`.
       (If no, we just return the pair `(hypotheses, conclusion)` as is.)
    2. If yes, we create a fresh variable & add an extra hypothesis where the fresh var is bound to the result of the function call.
    3. Additionally, checks for nonlinear variable occurrences (variables appearing multiple times) and creates fresh variables
       for all but the first occurrence, adding equality hypotheses between the fresh and original variables.
    4. We add the fresh variables to the `unknowns` set and the `constraints` map in `UnifyState`, where they map to `Undef` ranges.
    5. We then rewrite the conclusion, replacing occurrences of function calls and duplicate variables with fresh variables.
    The updated hypotheses, conclusion, a list of the names & types of the fresh variables produced, and new `LocalContext` are subsequently returned.
    - Note: it is the caller's responsibility to check that `conclusion` does indeed contain
      a non-trivial function application (e.g. by using `containsNonTrivialFuncApp`) -/
def linearizeAndFlatten
  (hypotheses : Array Expr) (conclusion : Expr) (outputIndices : List Nat) (localCtx : LocalContext) :
  UnifyM (Array Expr × Expr × List (Name × Expr) × LocalContext) := do
  -- Normalise `n + k` indices to `Nat.succ` chains *before* deciding what is unmatchable, so that an
  -- index written with arithmetic is matched as a pattern rather than linearized into an equality the
  -- scheduler can only discharge by enumeration. See `normalizeNatSuccIndices`.
  let conclusion := normalizeNatSuccIndices conclusion
  -- Phase 1: flatten function calls into fresh unknowns with equality hypotheses
  let funcAppExprs ← collectUnmatchableProperSubterms conclusion
  trace[plausible.deriving.arbitrary] m!"Unmatchable exprs: {funcAppExprs} In conclusion: {conclusion}"
  withLCtx' localCtx do

  let mut freshUnknownsAndTypes := #[]

  -- Handle function calls
  for i in List.range funcAppExprs.length do
    let funcAppExpr := funcAppExprs[i]!
    let funcAppType ← inferType funcAppExpr
    let freshUnknown := localCtx.getUnusedName <| (`unk).appendAfter s!"_{i}"

    UnifyM.insertUnknown freshUnknown
    UnifyM.update freshUnknown (.Undef funcAppType)
    freshUnknownsAndTypes := freshUnknownsAndTypes.push (freshUnknown, funcAppType)

  withLocalDeclsDND freshUnknownsAndTypes (fun freshVarExprs => do
    -- Association list mapping each function call to the corresponding fresh variable
    let funcCallEqualities := List.zip funcAppExprs freshVarExprs.toList

    let mut additionalHyps := #[]

    -- Add hypotheses for function calls
    for (funcAppExpr, newVarExpr) in funcCallEqualities do
      let newHyp ← mkEq newVarExpr funcAppExpr
      additionalHyps := additionalHyps.push newHyp

    trace[plausible.deriving.arbitrary] m!"Original Conclusion: {conclusion}"
    let conclusion := replaceExprsRecursivelyOnce conclusion funcCallEqualities []
    trace[plausible.deriving.arbitrary] m!"Rewritten Conclusion after flattening: {conclusion}"

    let functionsNewTypedVars := freshUnknownsAndTypes
    let functionsNewHyps := additionalHyps

    -- Phase 2: linearize repeated variables — each extra occurrence gets a fresh unknown + equality
    let varOccurrences := collectFVarOccurrences conclusion outputIndices

    trace[plausible.deriving.arbitrary] m!"varOccurences: {repr varOccurrences.toList} \n expr: {conclusion} \n outputIndices {outputIndices}"

    let nonlinearVars := varOccurrences.toList.filter (fun (_, count) => count > 1)

    -- Handle nonlinear variables
    let mut nonlinearReplacements := []

    let mut freshUnknownsAndTypes := #[]
    for (fvarId, count) in nonlinearVars do
      let originalVar := mkFVar fvarId
      let varType ← inferType originalVar
      if varType.isSort then continue
      let varName ← fvarId.getUserName

      -- Create count-1 fresh variables (keeping first occurrence as original)
      for i in List.range (count - 1) do
        let freshName := varName.appendAfter s!"_{i + 1}"
        let freshUnknown := localCtx.getUnusedName freshName
        UnifyM.insertUnknown freshUnknown
        UnifyM.update freshUnknown (.Undef varType)
        freshUnknownsAndTypes := freshUnknownsAndTypes.push (freshUnknown, varType)
        nonlinearReplacements := (originalVar, freshUnknown) :: nonlinearReplacements

     -- We use `withLocalDecl` to add all the fresh variables produced to the local context
    withLocalDeclsDND freshUnknownsAndTypes (fun freshVarExprs => do
      -- Map nonlinear variable replacements to fresh variables
    let nonlinearVarEqualities := List.zip (nonlinearReplacements.reverse.map (·.1)) (freshVarExprs.toList)
    let mut additionalHyps := #[]
    -- Add hypotheses for nonlinear variables
    for (originalVar, freshVar) in nonlinearVarEqualities do
      let newHyp ← mkEq freshVar originalVar
      additionalHyps := additionalHyps.push newHyp

    let updatedHypotheses := hypotheses ++ additionalHyps ++ functionsNewHyps

    trace[plausible.deriving.arbitrary] m!"Flattened Conclusion: {conclusion}"
    let rewrittenConclusion := replaceExprsRecursivelyOnce conclusion nonlinearVarEqualities outputIndices
    trace[plausible.deriving.arbitrary] m!"Rewritten Conclusion after linearizing: {rewrittenConclusion}"


    -- Insert the fresh variable into the bound-variable context
    return (updatedHypotheses, rewrittenConclusion, freshUnknownsAndTypes.toList ++ functionsNewTypedVars.toList, ← getLCtx)

    )
  )


/-- Unifies each argument in the conclusion of an inductive relation with the top-level arguments to the relation
    (using the unification algorithm from Generating Good Generations),
    and subsequently computes a *naive* schedule for a generator/enumerator/checker (indicated by the `deriveSort`).

    Note: this function processes the entire type of the constructor within the same `LocalContext`
    (the one produced by `forallTelescopeReducing`).

    This function takes the following as arguments:
    - The name of the inductive relation `inductiveName`
    - The constructor name `ctorName`
    - The sort of function we are deriving (`deriveSort`) (either a generator, enumerator or a checker)
    - The names of inputs `inputNames` (arguments to the derived function)
    - An option `outputNameTypeOption` containing the name & type of the output (value to be produced)
      + This option should be `some` pair if `deriveSort = .Generator` or `.Enumerator`, and none otherwise
    - An array of unknowns (`unknownsArray`), which are provided to the unification algorithm
      + This array should be non-empty if `deriveSort = .Generator` or `.Enumerator`, and empty otherwise
      + Note: when `deriveSort == .Generator / .Enumerator`, it is the caller's responsibility to ensure that
        `unknowns == inputNames ∪ outputNames`, i.e. `unknowns` contains all args to the inductive relation
        listed in order, which coincides with `inputNames ∪ outputNames` -/
structure ScheduleResult where
  schedule : Schedule
  schedulesConsidered : Nat
  score : Score
  deriving Repr

/-- Probe for *delegated producers*: candidate output variables that, although
    they appear under a function application in an equality premise (and so
    cannot be produced by inverting the function), can nonetheless be produced
    via a user- or auto-supplied `ArbitrarySizedSuchThat` / `EnumSizedSuchThat`
    instance for the whole equality.

    For each equality premise `lhs = rhs` among `hypExprs` and each candidate
    output variable `v` (named in `outputNames`) that occurs in it, we build the
    property `fun (v : τ) => lhs = rhs` and check whether an instance of the
    appropriate constrained-producer class exists. If so, `v` is *delegable*:
    the scheduler is then permitted to produce it by calling that instance,
    rather than falling back to generate-and-test.

    Delegability is *per premise*: the same name may be delegable via one
    equality (as that instance's output) yet be a plain input to another (e.g.
    the context `Γ` is produced by `Γ = f x` but is an *input* to `Γ[i]? = τ`).
    We therefore return, for each input premise, the subset of `outputNames`
    delegable *via that premise* — aligned positionally with `hypExprs`. The
    caller pairs these with the corresponding `HypothesisExpr`s so the scheduler
    only treats a variable as produced by the premise that can actually produce
    it. When no instance is in scope every entry is empty and downstream
    scheduling is unchanged, so the feature is strictly additive. -/
def computeDelegableVars (hypExprs : Array Expr) (outputNames : List Name)
    (prodSort : Schedules.ProducerSort) : MetaM (Array (List Name)) := do
  let className := match prodSort with
    | .Generator => ``ArbitrarySizedSuchThat
    | .Enumerator => ``EnumSizedSuchThat
  let lctx ← getLCtx
  -- Resolve each candidate output name to its local fvar (if present).
  let outputFVars : List (Name × Expr) := outputNames.filterMap (fun n =>
    (lctx.findFromUserName? n).map (fun d => (n, d.toExpr)))
  let mut delegableByHyp : Array (List Name) := #[]
  for hyp in hypExprs do
    let mut delegableHere : List Name := []
    -- Only equality premises are probed.
    if let some (_, lhs, rhs) := hyp.eq? then
      for (name, fvar) in outputFVars do
        if name ∈ delegableHere then continue
        -- Only relevant if `v` actually occurs in the premise.
        unless (lhs.containsFVar fvar.fvarId! || rhs.containsFVar fvar.fvarId!) do
          continue
        let ty ← inferType fvar
        let prop ← mkLambdaFVars #[fvar] hyp
        let instTy ← mkAppM className #[ty, prop]
        if let .some _ ← trySynthInstance instTy then
          delegableHere := name :: delegableHere
    delegableByHyp := delegableByHyp.push delegableHere
  return delegableByHyp

/-- `specimen.fundep`: the variables of a generator's rule that its inputs determine: those of the
    conclusion's inputs, then the dependents of every premise (other than the `skip`th) with a
    declared dependency (`Fundep.depsOf`) whose determinants are determined, to a fixpoint. -/
private def fundepDetermined (hyps : Array (Expr × List Specimen.Fundep.Dep)) (init : Std.HashSet FVarId)
    (skip : Nat) : Std.HashSet FVarId := Id.run do
  let mut bound := init
  let mut changed := true
  while changed do
    changed := false
    for h : k in [:hyps.size] do
      if k == skip then continue
      let (hyp, deps) := hyps[k]
      let args := hyp.getAppArgs
      for d in deps do
        let det := d.determinants.all fun i =>
          (args[i]?.map fun a => (Lean.collectFVars {} a).fvarIds.all bound.contains).getD false
        unless det do continue
        for j in d.dependents do
          for f in (Lean.collectFVars {} (args[j]?.getD (.sort .zero))).fvarIds do
            unless bound.contains f do
              bound := bound.insert f
              changed := true
  return bound

/-- `specimen.fundep`: in a generator's rule, a premise `R a…` with a declared dependency
    (`Fundep.depsOf`) whose determinants are determined (`fundepDetermined`, by the inputs and the
    other premises) has each argument it fixes exactly replaced by a fresh variable `v`, with a premise
    `a = id v` added, when the other premises determine `a` too, or (`specimen.fundepUnbound`) when
    `a` is a pattern rather than a variable. The scheduler can then only bind `v` from `R` (the `id`
    keeps the equality from producing it), so `R` is called with the dependent position as an output
    and the original is checked, or matched, after. A dependent the premise alone determines, a plain
    variable, needs no rewrite: `R` produces it. -/
def fundepRewrite (hyps : Array Expr) (concl : Expr) (outputIndices : List Nat)
    (fresh : List (Name × Expr)) : MetaM (Array Expr × List (Name × Expr) × LocalContext) := do
  let cargs := concl.getAppArgs
  let mut init : Std.HashSet FVarId := {}
  for h : i in [:cargs.size] do
    unless outputIndices.contains i do
      for f in (Lean.collectFVars {} (cargs[i]'h.2.1)).fvarIds do init := init.insert f
  let withDeps ← hyps.mapM fun hyp => do
    match hyp.getAppFn.constName? with
    | some rel => return (hyp, ← Specimen.Fundep.depsOf rel)
    | none => return (hyp, [])
  let unbound := specimen.fundepUnbound.get (← getOptions)
  let mut lctx ← getLCtx
  let mut out := hyps
  let mut eqs : Array Expr := #[]
  let mut fresh := fresh
  for h : k in [:withDeps.size] do
    let (hyp, deps) := withDeps[k]
    if deps.isEmpty then continue
    let bound := fundepDetermined withDeps init k
    let usesBound (e : Expr) : Bool := (Lean.collectFVars {} e).fvarIds.all bound.contains
    let mut args := hyp.getAppArgs
    for d in deps do
      unless d.determinants.all fun i => (args[i]?.map usesBound).getD false do continue
      for j in d.exact do
        let some a := args[j]? | continue
        unless usesBound a || (unbound && !a.isFVar) do continue
        let ty ← withLCtx' lctx (inferType a)
        let lvl ← withLCtx' lctx do
          let s ← whnf (← inferType ty)
          match s with
          | .sort u => pure u
          | _ => throwError "fundepRewrite: {ty} is not a type"
        let name := lctx.getUnusedName (Name.mkSimple s!"fd_{k}_{j}")
        let fv ← mkFreshFVarId
        lctx := lctx.mkLocalDecl fv name ty
        args := args.set! j (.fvar fv)
        eqs := eqs.push (mkApp3 (mkConst ``Eq [lvl]) ty a (mkApp2 (mkConst ``id [lvl]) ty (.fvar fv)))
        fresh := fresh ++ [(name, ty)]
    out := out.set! k (mkAppN hyp.getAppFn args)
  return (out ++ eqs, fresh, lctx)

def getScheduleForInductiveRelationConstructor
  (inductiveName : Name) (ctorName : Name) (inputNames : List Name)
  (deriveSort : DeriveSort) (outputNameTypeOption : Option (List (Name × Expr × Nat))) (unknownsArray : Array Unknown) (localCtx : LocalContext) (recFnName : Name := defaultRecFnName deriveSort)
  (depMemo : Std.HashMap SpecKey MemoEntry := {})
  (memoRef : Option (IO.Ref (Std.HashMap SpecKey MemoEntry)) := none)
  (deriveDep : SpecKey → MetaM Unit := fun _ => pure ()) : UnifyM ScheduleResult := do
  trace[plausible.deriving.arbitrary] "Schedule requested for inductive {inductiveName}'s constructor, {ctorName} with inputs: {inputNames} and variables: {unknownsArray}"

  let ctorInfo ← getConstInfoCtor ctorName
  let ctorType := ctorInfo.type

  withLCtx' localCtx do

  -- Stay within the forallTelescope scope for all processing
  forallTelescopeReducing ctorType (cleanupAnnotations := true) (fun forAllVarsAndHyps conclusion => do
    -- Collect all the universally-quantified variables + hypotheses
    -- Universally-quantified variables `x : τ` are represented using `(some x, τ)`
    -- Hypotheses are represented using `(none, hyp)` (first component is `none` since a hypothesis doesn't have a name)
    let forAllVarsAndHypsWithTypes ← forAllVarsAndHyps.mapM (fun fvar => do
      let localCtx ← getLCtx
      let localDecl := localCtx.get! fvar.fvarId!
      let userName := localDecl.userName
      if !(← isPremiseBinder localDecl) then
        return (some userName, localDecl.type)
      else
        return (none, localDecl.type))

    -- Extract the universally quantified variables
    let forAllVars := forAllVarsAndHypsWithTypes.filterMap (fun (nameOpt, ty) =>
      match nameOpt with
      | some name => some (name, ty)
      | none => none) |>.toList

    -- Extract hypotheses (which correspond to pairs in `forAllVarsAndHypsWithTypes` where the first component is `none`)
    let hypotheses := forAllVarsAndHypsWithTypes.filterMap (fun (nameOpt, tyExpr) =>
      match nameOpt with
      | none => some tyExpr
      | some _ => none)

    let outputIndices := match outputNameTypeOption with
      | some outputs => outputs.map (fun (_, _, idx) => idx)
      | none => []

    -- For each function call in the cocnlusion, rewrite it by introducing a fresh variable
    -- equal to the result of the function call, and adding an extra hypothesis asserting equality
    -- between the function call and the variable.
    -- `freshNamesAndTypes` is a list containing the names & types of the fresh variables produced during this procedure.
    let (updatedHypotheses, updatedConclusion, freshNamesAndTypes, updatedLocalCtx) ←
      linearizeAndFlatten hypotheses conclusion outputIndices (← getLCtx)
    -- `specimen.fundep`: a premise's dependent arguments, where its determinants are inputs, become
    -- fresh outputs checked against the originals (`fundepRewrite`).
    let (updatedHypotheses, freshNamesAndTypes, updatedLocalCtx) ←
      -- Every producing sort, and checkers: an enumerator or checker types the determined premise
      -- and reads the dependent argument off it, rather than enumerating it and checking.
      if deriveSort != .Theorem && specimen.fundep.get (← getOptions) then
        withLCtx' updatedLocalCtx <| fundepRewrite updatedHypotheses updatedConclusion outputIndices
          freshNamesAndTypes
      else pure (updatedHypotheses, freshNamesAndTypes, updatedLocalCtx)
    -- Enter the updated `LocalContext` containing the fresh variable that was created when rewriting the conclusion
    withLCtx' updatedLocalCtx (do
      let hypothesisExprs := (← monadLift (updatedHypotheses.toList.mapM (exprToHypothesisExpr ctorName))).toArray
      -- Where `linearizeAndFlatten`'s non-linearity equalities sit: straight after the declared premises,
      -- before the function-call equalities. Told apart by their right-hand side — `fresh = original`
      -- has a variable there, `fresh = f x` an application. Pinned and recorded premise orders are in
      -- the interpreter's basis, which has no premise for these (see `searchBestScheduleM`).
      let nonlinearBlock : Nat × Nat :=
        let tail := (updatedHypotheses.toList.drop hypotheses.size)
        let isNl := fun (e : Expr) => e.isAppOfArity ``Eq 3 && (e.getArg! 2).isFVar
        (hypotheses.size, (tail.takeWhile isNl).length)

      trace[plausible.deriving.arbitrary] m!"Hypotheses to be ordered as HypothesisExprs: {updatedHypotheses}"

      -- Creates the initial `UnifyState` needed for the unification algorithm
      let initialUnifyState ←
        match deriveSort with
        | .Generator | .Enumerator =>
           match outputNameTypeOption with
          | none => throwError "Output name & type not specified when deriving producer"
          | some outputs =>
            let outputNamesTypes := outputs.map (fun (n, ty, _) => (n, ty))
            pure $ mkProducerInitialUnifyState inputNames outputNamesTypes forAllVars hypothesisExprs.toList
        | .Checker | .Theorem => pure $ mkCheckerInitialUnifyState inputNames forAllVars hypothesisExprs.toList



      -- Extend the current state with the contents of `initialUnifyState`
      UnifyM.extendState initialUnifyState

      trace[plausible.deriving.arbitrary] m!"Initial Unify State: \n{← get}"

      -- Get the ranges corresponding to each of the unknowns
      -- For producers, we simply use the `unknownsArray` that this function receives as an argument
      -- For checkers, there is no notion of `unknowns` (all arguments to the inductive relation are inputs to the checker),
      -- so we can just use `inputNames`
      let unknowns:=
        if deriveSort.isProducer then
          unknownsArray
        else
          inputNames.toArray
      let unknownRanges ← unknowns.mapM processCorrespondingRange
      let unknownArgsAndRanges := unknowns.zip unknownRanges

      trace[plausible.deriving.arbitrary] m!"Unify State after processing unknown ranges: \n{← get}"

      -- Compute the appropriate `Range` for each argument in the constructor's conclusion
      let conclusionArgs := updatedConclusion.getAppArgs
      let conclusionRanges ← conclusionArgs.mapM convertExprToRangeInCurrentContext
      let conclusionArgsAndRanges := conclusionArgs.zip conclusionRanges

      for ((_, r1), (_, r2)) in conclusionArgsAndRanges.zip unknownArgsAndRanges do
        unify r1 r2
        trace[plausible.deriving.arbitrary] m!"Current Unify State after unifying {r1} and {r2} \n: {← get}"
        assert! (← get).equalities.isEmpty

      -- Convert the conclusion from an `Expr` to a `HypothesisExpr`
      let conclusionExpr ← exprToHypothesisExpr ctorName updatedConclusion

      let ctorNameOpt :=
        match deriveSort with
        | .Generator | .Enumerator => some ctorName
        | .Checker | .Theorem => none

      let (outputVars, recCall) ←
        match deriveSort with
        | .Generator | .Enumerator =>
          match outputNameTypeOption with
          | none => throwError "Error: output name & type not specified when deriving producer"
          | some outputs =>
          let outputNames := outputs.map (fun (n, _, _) => n)
          let outputIdxs := outputNames.map (fun n => unknowns.idxOf n)
          pure (outputNames, (inductiveName, outputIdxs))
        | .Checker | .Theorem => pure ([], (inductiveName, []))

      -- Determine the appropriate `ScheduleSort` (right now we only produce `ScheduleSort`s for `Generator`s)
      let scheduleSort ← getScheduleSort
        conclusionExpr
        (outputVars := outputVars)
        (ctorNameOpt := ctorNameOpt)
        (deriveSort := deriveSort)
        (returnOption := true)

      -- Check which universally-quantified variables have a `Fixed` range,
      -- so that we can supply them to `possibleSchedules` as the `fixedVars` arg

      let updatedForAllVars := forAllVars ++ freshNamesAndTypes
      let fixedVars ← updatedForAllVars.filterMapM (fun (v, _) => do
        if (← UnifyM.isUnknownFixed v) then
          return some v
        else
          return none)

      -- Include any fresh variables produced (when rewriting function calls in conclusions)
      -- in the list of universally-quantified variables
      let updatedForAllVars := List.map (fun (n,ty) => ⟨n,ty⟩) updatedForAllVars
      trace[plausible.deriving.arbitrary] m!"Updated ForAll Vars: {repr updatedForAllVars}"
      trace[plausible.deriving.arbitrary] m!"Fixed Vars: {repr fixedVars}"

      -- Enumerate candidate hypothesis orderings and select the best schedule.
      -- Two paths:
      --   • Monadic (bundle.usesMonadicPath): uses searchBestScheduleM with
      --     branch-and-bound pruning and on-demand dependency derivation.
      --   • Legacy: eagerly enumerates via possibleSchedules (LazyList),
      --     scores post-hoc. Used when memoRef is unavailable (standalone
      --     derive_checker / derive_generator without the mutual pipeline).
      let multiOutput := Lean.Option.get (← getOptions) specimen.multiOutput
      let bundle ← Scoring.getActiveScorerBundle
      let key : SpecKey := { inductiveName := inductiveName, outputIndices := (Prod.snd recCall), deriveSort := deriveSort }
      let limit := Lean.Option.get (← getOptions) specimen.searchLimit

      -- Probe for delegated producers: not-yet-bound variables that, although
      -- they sit under a function application in an equality premise, can be
      -- produced via an `ArbitrarySizedSuchThat`/`EnumSizedSuchThat` instance for
      -- that equality. Candidates are the constructor's universally-quantified
      -- variables that are not inputs (`fixedVars`). Empty (hence
      -- behavior-preserving) when no such instance exists.
      --
      -- Delegability is recorded *per premise* (`computeDelegableVars` returns
      -- one entry per element of `updatedHypotheses`, positionally aligned with
      -- `hypothesisExprs`): the same variable may be delegable via one equality
      -- yet a plain input to another, so a flat set would let a premise wrongly
      -- "produce" a variable that is really one of its inputs.
      let delegationCandidates : List Name :=
        (updatedForAllVars.map (fun (v : TypedVar) => v.var)).filter (· ∉ fixedVars)
      let delegableByHyp ← monadLift <|
        computeDelegableVars updatedHypotheses delegationCandidates
          (convertDeriveSortToProducerSort deriveSort)
      let delegableMap : Schedules.DelegableMap :=
        (hypothesisExprs.zip delegableByHyp).toList.filter (!·.snd.isEmpty)
      unless delegableMap.isEmpty do
        trace[plausible.deriving.arbitrary] m!"Delegable output vars by premise (via constrained-producer instance): {repr delegableMap}"

      let searchStart ← IO.monoNanosNow

      let (bestSchedule, bestScore, countProcessed) ←
        if bundle.usesMonadicPath && memoRef.isSome then do
          match memoRef with
          | none => unreachable!
          | some ref =>
          let result ← monadLift <| searchBestScheduleM
            (ctorName := ctorName) (vars := updatedForAllVars)
            (hypotheses := hypothesisExprs.toList) (deriveSort := deriveSort)
            (recCall := recCall) (fixedVars := fixedVars) (recFnName := recFnName)
            (multiOutput := multiOutput) (bundle := bundle) (memo := ref)
            (key := key) (limit := limit) (deriveDep := deriveDep)
            (delegableMap := delegableMap) (nonlinearBlock := nonlinearBlock)
          match result with
          | some (steps, score, count) => pure (steps, score, count)
          | none => throwError m!"Unable to compute any possible schedules (monadic path)"
        else do
          -- Legacy path: structural pruning with post-hoc bundle scoring
          let possibleSchedules := possibleSchedules
            (vars := updatedForAllVars)
            (hypotheses := hypothesisExprs.toList)
            ctorName deriveSort recCall fixedVars recFnName multiOutput delegableMap
          match possibleSchedules with
          | .lnil => throwError m!"Unable to compute any possible schedules"
          | .lcons fstSchdM rest =>
          let (fstSchd, countSeen) ← fstSchdM
          let inputVarSet := Std.HashSet.ofList fixedVars
          -- Scored without `unbounded`: this path derives no dependencies or total workers, so every
          -- dependency would read as finite.
          let scoreSchedule := fun (steps : List ScheduleStep) => do
            let stepScores ← withOptions (·.setBool `specimen.emitTotal false) <|
              steps.mapM fun step => bundle.stepScorer key depMemo inputVarSet step
            return bundle.scheduleScorer stepScores
          let mut countProcessed := 1
          let mut bestScore ← scoreSchedule fstSchd
          let mut bestSchedule := fstSchd
          trace[plausible.deriving.results] m!"First Schedule: {ppScheduleSteps bestSchedule} \nScore: {bundle.reprScore bestScore}\nSchedules Considered: {repr countSeen}\nSchedules Processed: {repr countProcessed}"
          for schdM in rest.get do
            let (schd, countSeen) ← schdM
            let score ← scoreSchedule schd
            countProcessed := countProcessed + 1
            if bundle.isBetter score bestScore then
              bestSchedule := schd
              bestScore := score
              trace[plausible.deriving.results] m!"Better Schedule: {ppScheduleSteps bestSchedule} \nScore: {bundle.reprScore bestScore}\nSchedules Considered: {repr countSeen}\nSchedules Processed: {repr countProcessed}"
            if countProcessed > limit then
              break
          pure (bestSchedule, bestScore, countProcessed)

      let searchEnd ← IO.monoNanosNow
      trace[plausible.deriving.results] m!"Chosen Schedule: {ppScheduleSteps bestSchedule} \nScore: {bundle.reprScore bestScore}\nSchedules Processed: {repr countProcessed}"
      trace[plausible.deriving.results] m!"  Search time: {(searchEnd - searchStart) / 1000000}ms"

      -- Update the best schedule with the result of unification
      let unifyStart ← IO.monoNanosNow
      let updatedBestSchedule ← updateScheduleSteps bestSchedule
      let unifyEnd ← IO.monoNanosNow
      trace[plausible.deriving.results] m!"  Unify time: {(unifyEnd - unifyStart) / 1000000}ms"
      let finalState ← get

      -- Takes the `patterns` and `equalities` fields from `UnifyState` (created after
      -- the conclusion of a constructor has been unified with the top-level arguments to the inductive relation),
      -- convert them to the appropriate `ScheduleStep`s, and prepends them to the `naiveSchedule`
      let finalSchedule := addConclusionPatternsAndEqualitiesToSchedule finalState.patterns finalState.equalities (updatedBestSchedule, scheduleSort)
      pure { schedule := finalSchedule, schedulesConsidered := countProcessed, score := bestScore })
  )


/-- Unifies each argument in the conclusion of an inductive relation with the top-level arguments to the relation
    (using the unification algorithm from Generating Good Generations),
    and subsequently computes a *naive* generator schedule for a sub-generator corresponding to the constructor
    (using the schedules discussed in Testing Theorems).

    This function takes the following as arguments:
    - The name of the inductive relation `inductiveName`
    - The constructor name `ctorName`
    - The names, types, and indices of the outputs (values to be generated)
    - The names of inputs `inputNames` (arguments to the generator)
    - An array of `unknowns` (the arguments to the inductive relation)
      + Note: `unknowns == inputNames ∪ outputNames`, i.e. `unknowns` contains all args to the inductive relation
        listed in order, which coincides with `inputNames ∪ outputNames` -/
def getProducerScheduleForInductiveConstructor
  (inductiveName : Name) (ctorName : Name) (outputNamesTypesIndices : List (Name × Expr × Nat)) (inputNames : List Name)
  (unknowns : Array Unknown) (deriveSort : DeriveSort) (localCtx : LocalContext) (recFnName : Name := defaultRecFnName deriveSort)
  (depMemo : Std.HashMap SpecKey MemoEntry := {})
  (memoRef : Option (IO.Ref (Std.HashMap SpecKey MemoEntry)) := none)
  (deriveDep : SpecKey → MetaM Unit := fun _ => pure ()) : UnifyM ScheduleResult :=
  getScheduleForInductiveRelationConstructor inductiveName ctorName inputNames deriveSort (some outputNamesTypesIndices) unknowns localCtx recFnName depMemo memoRef deriveDep


/-- When `specimen.precomputeWeights` is set, partially evaluate a constructor weight
    expression under the runtime `size` binder. `finalWeight` is a term mentioning the
    runtime size variable `sizePrimeName` and, otherwise, only literals baked in at
    elaboration time (the weight/modifier function, ctor name, output indices, derive
    sort, per-mille badness `Nat`, `isRec`, and the base/rec/rec-call counts).

    We elaborate it with `size` bound to a fresh free variable named `sizePrimeName`,
    then `simp` it — unfolding the weight/modifier definitions (`unfoldNames`) and
    running the default simprocs with `decide := true`, which folds away everything that
    doesn't depend on `size` (quality buckets, name matches, count arithmetic — all closed
    `Nat`/`Name` literals now that badness is a `Nat`) while preserving `if`/`match`
    surface structure (unlike `Meta.reduce`, which normalizes a symbolic `if size == 0`
    into a raw `Bool.rec` that fails to delaborate). We delaborate the residual back to a
    term, reporting alongside it whether the residual folded all the way to a closed numeral.
    `extraBinder` is a further `Nat` variable the term may mention (see `foldedWeight`, which
    folds a weight modifier against a symbolic base). The `size` variable survives only where the original expression used it
    (delaborated to the same `sizePrimeName` ident, which the surrounding generated code
    binds); constructors that don't depend on `size` (e.g. base ctors, whose weight uses
    size `0`) fold to a literal with no `size` reference. The residual is definitionally
    equal to the input, so it is always well-typed; on the option being off, remaining
    metavariables, or any elaboration/simp/delaboration failure we return the original
    term unchanged. -/
private def precomputeWeight (finalWeight : TSyntax `term) (sizePrimeName : Name)
    (unfoldNames : List Name) (extraBinder : Option Name := none) :
    TermElabM (TSyntax `term × Bool) := do
  unless Lean.Option.get (← getOptions) specimen.precomputeWeights do
    return (finalWeight, false)
  let key := s!"{finalWeight.raw.prettyPrint}|{sizePrimeName}|{unfoldNames}|{extraBinder}|{← getCurrNamespace}"
  if let some r := (← weightFoldCache.get)[key]? then return r
  let t0 ← IO.monoMsNow
  let r ← precomputeWeightCore finalWeight sizePrimeName unfoldNames extraBinder
  timerLog s!"  weightfold {(← IO.monoMsNow) - t0} ms {key.take 80}"
  weightFoldCache.modify (·.insert key r)
  return r
where precomputeWeightCore (finalWeight : TSyntax `term) (sizePrimeName : Name)
    (unfoldNames : List Name) (extraBinder : Option Name) : TermElabM (TSyntax `term × Bool) := do
  try
    withLocalDeclD sizePrimeName (mkConst ``Nat) fun _ => do
    -- `extraBinder` is bound the same way, so a term mentioning it elaborates and the residual
    -- delaborates back to an ident of the same name — which the caller then binds.
    let withExtra : (Unit → TermElabM (TSyntax `term × Bool)) → TermElabM (TSyntax `term × Bool) :=
      fun k => match extraBinder with
        | none => k ()
        | some n => withLocalDeclD n (mkConst ``Nat) fun _ => k ()
    withExtra fun _ => do
      let e ← Term.elabTermEnsuringType finalWeight (some (mkConst ``Nat))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then return (finalWeight, false)
      -- Unfold the weight definitions and reduce the matches on what is closed first: a `match` on the
      -- constructor's name with string patterns `simp` decides one pattern at a time, the fall-through
      -- case in over a second, where reducing the matcher compares the literals directly.
      let e ← Meta.transform e (pre := fun x => do
        if let some c := x.getAppFn.constName? then
          if unfoldNames.contains c then
            if let some x' ← unfoldDefinition? x then return .visit x'.headBeta
        match ← reduceMatcher? x with
        | .reduced x' => return .visit x'.headBeta
        | _ => return .continue)
      let mut thms : SimpTheorems ← getSimpTheorems
      for n in unfoldNames do
        thms ← thms.addDeclToUnfold n
      let ctx ← Simp.mkContext (config := { decide := true }) (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let (r, _) ← simp e ctx (simprocs := #[← Simp.getSimprocs])
      return (← PrettyPrinter.delab r.expr, (r.expr.rawNatLit?.isSome || r.expr.nat?.isSome))
  catch _ =>
    return (finalWeight, false)

/-- Emit a constructor's branch weight: `weightFn` applied to `args`, optionally passed through a
    `CtorWeightModifier`, with both folded at elaboration time by `precomputeWeight`.

    The two are folded in **separate** `simp` calls, and that is the whole point. Folding
    `mod (weightFn …) …` in one call unfolds the modifier, which substitutes the base-weight
    *expression* at every mention of its `base` parameter — and every modifier mentions `base`
    twice (once to preserve a zero weight, once to scale it). A tuned recursive constructor then comes
    out as

        ((if size' = 0 then 0 else max 1 size' * 2).min 1).max
          ((if size' = 0 then 0 else max 1 size' * 2) * 16000 / 1000)

    recomputing the size-dependent base on every branch construction. Binding it in the emitted term
    does not help: `simp` inlines both `let` (zeta, which `Simp.Config.zeta := false` does not stop
    here) and `have` (`letFun`). So the base is kept out of the modifier's fold instead — the
    modifier is folded against a *symbolic* `base`, which `simp` cannot inline — and the two
    residuals are joined by a `have` afterwards.

    When the base folds to a closed numeral (base constructors, whose weight is taken at size `0`)
    there is nothing to share, so it is substituted in directly and the whole weight folds to one
    literal. -/
private def foldedWeight (weightFnIdent : Ident) (modifierIdent : Option Ident)
    (args : Array (TSyntax `term)) (sizePrimeName : Name) : TermElabM (TSyntax `term) := do
  let baseApp ← `($weightFnIdent $args*)
  let (base, baseIsLit) ← precomputeWeight baseApp sizePrimeName [weightFnIdent.getId]
  match modifierIdent with
  | none => return base
  | some modIdent =>
    if baseIsLit then
      let (w, _) ← precomputeWeight (← `($modIdent $base $args*)) sizePrimeName
        [weightFnIdent.getId, modIdent.getId]
      return w
    let baseName := (← getLCtx).getUnusedName `baseW
    let baseIdent := mkIdent baseName
    let (modBody, _) ← precomputeWeight (← `($modIdent $baseIdent $args*)) sizePrimeName
      [modIdent.getId] (extraBinder := baseName)
    -- Sharing is only worth a binding if the residual actually uses the base more than once. An
    -- arm that leaves the weight alone folds to `baseW` itself, and `have baseW := e; baseW` would
    -- be strictly worse than `e`.
    let rec uses : Syntax → Nat
      | .ident _ _ n _ => if n == baseName then 1 else 0
      | .node _ _ as => as.foldl (fun acc a => acc + uses a) 0
      | _ => 0
    if uses modBody ≤ 1 then
      return ⟨modBody.raw.replaceM (m := Id) fun stx =>
        if stx.isIdent && stx.getId == baseName then some base else none⟩
    `(have $baseIdent := $base; $modBody)

/-- One weighted branch of a derived generator. Basalt's `Backtrack.backtrack` takes its branches as
    functions (`Nat × (Unit → G α)`), so under `specimen.emitBasalt` the producer is
    wrapped in `fun (_ : Unit) => …` and only the branch `backtrack` selects is ever built. Plausible's
    `backtrack` takes the generator itself.

    The binder type is written out because under input dispatch the branch sits inside
    `List.filterMap`, where it has no expected type, and `fun () => …` there leaves a universe
    constraint unsolved (Cedar's `HasType`). -/
private def weightedBranch (weight subProducer : TSyntax `term) : TermElabM (TSyntax `term) := do
  if Lean.Option.get (← getOptions) specimen.emitBasalt then
    `( ($weight, fun (_ : $(mkIdent ``Unit)) => $subProducer) )
  else
    `( ($weight, $subProducer) )

/-- An enumerator's branch: under `specimen.emitBasalt` a weighted function like a generator's, weight
`1` since an enumeration reads only whether a weight is zero; otherwise the producer itself. -/
private def enumeratorBranch (subProducer : TSyntax `term) : TermElabM (TSyntax `term) := do
  if Lean.Option.get (← getOptions) specimen.emitBasalt then weightedBranch (← `(1)) subProducer
  else pure subProducer

/-- Whether this derive filters its generator branches by their input guard (`specimen.dispatchInputs`). -/
private def dispatching (sort : DeriveSort) : CoreM Bool :=
  return sort == .Generator && specimen.dispatchInputs.get (← getOptions)

/-- Wrap one generator branch as `some branch`, or `if guard then some branch else none` when its schedule
    starts with input matches (`MExp.inputGuard?`). Identity when not dispatching. -/
private def guardIf (sort : DeriveSort) (steps : List ScheduleStep) (t : TSyntax `term) :
    TermElabM (TSyntax `term) := do
  if !(← dispatching sort) then return t
  match ← MExp.inputGuard? steps with
  | some g => `(if $g then some $t else none)
  | none => `(some $t)

/-- A recursive constructor's stand-in for the `size = 0` pool, where it cannot recurse: its
    conclusion matched against the inputs and, where it matches, `Specimen.truncated`
    (`MExp.truncationToMExp`), with the input guard dispatch would give its branch. -/
private structure Truncation where
  guard? : Option (TSyntax `term)
  body : TSyntax `term

/-- Under `specimen.emitBasalt`, a recursive constructor's truncation for the `size = 0` pool; `none`
    off the Basalt path, where the size-`0` pool is the non-recursive constructors alone. -/
private def truncationBranch (sort : DeriveSort) (steps : List ScheduleStep) (outputType : Expr)
    (fuelPrimeName targetInductive : Name) : TermElabM (Option Truncation) := do
  unless Lean.Option.get (← getOptions) specimen.emitBasalt && (sort == .Generator || sort == .Enumerator) do
    return none
  let (body, _) ← StateT.run (s := #[]) (do
    let mexp ← MExp.truncationToMExp steps (.MId `initSize) outputType
      (fuelPrimeName := fuelPrimeName) (targetInductive := targetInductive)
    MExp.mexpToTSyntax mexp sort)
  let guard? ← if ← dispatching sort then MExp.inputGuard? steps else pure none
  return some { guard?, body }

/-- The `size = 0` pool's truncation branches. An enumerator gets one per recursive constructor, of
    weight `1` (the default weight function gives a recursive constructor `0` at size `0`, and a
    branch of weight `0` is never tried, so it could never say the search was cut short), since its
    labels are what `EnumeratesWith` relates. A generator gets one branch for all of them,
    `Specimen.truncations`: the constructors' matches and checks run in `Specimen.Label`, and the
    branch fails with their labels joined, as the search over the separate branches would, since
    those cannot succeed and draw nothing. Every pick of a separate branch was a wasted step — with 67
    recursive constructors, `HasType`'s pool spent 39% of its picks on them. Its guard is the
    disjunction of theirs: where none holds, every truncation refutes. The bodies are a strict list,
    so each pick of the joined branch evaluates all of them, with their input-only `DecOpt` checks:
    a net win for Cedar's, but a relation with expensive checks on many recursive constructors pays
    for every one where a search that succeeded on a non-recursive branch could have stopped earlier. -/
private def truncationPool (sort : DeriveSort) (ts : Array Truncation) :
    TermElabM (Array (TSyntax `term)) := do
  let guarded (g? : Option (TSyntax `term)) (t : TSyntax `term) : TermElabM (TSyntax `term) := do
    if !(← dispatching sort) then return t
    match g? with
    | some g => `(if $g then some $t else none)
    | none => `(some $t)
  if ts.isEmpty then return #[]
  if sort != .Generator then
    return ← ts.mapM fun t => do guarded t.guard? (← weightedBranch (← `(1)) t.body)
  let labelTy := mkIdent (Name.mkStr2 "Specimen" "Label")
  let bodies ← ts.mapM fun t => `(($t.body : $labelTy _))
  let branch ← weightedBranch (← `(1))
    (← `($(mkIdent (Name.mkStr2 "Specimen" "truncations")) [$bodies,*]))
  let guard? ← ts.foldlM (init := some none) fun acc t => do
    match acc, t.guard? with
    | some none, some g => pure (some (some g))
    | some (some a), some g => pure (some (some (← `((($a : Bool) || ($g : Bool))))))
    | _, _ => pure none
  return #[← guarded guard?.join branch]

/-- The branch list handed to `backtrack`: the guarded branches that pass, or the plain list when not
    dispatching. When no branch has a guard, the plain list is emitted too — every entry would be `some`,
    so the `filterMap` would cost a pass and filter nothing, and generators with nothing to dispatch on stay
    byte-identical to what they were. -/
private def producerListTerm (sort : DeriveSort) (xs : Array (TSyntax `term)) : TermElabM (TSyntax `term) := do
  if !(← dispatching sort) then return ← `([$xs,*])
  let unguarded : Option (Array (TSyntax `term)) := xs.mapM fun x =>
    match x with
    | `(some $t) => some t
    | _ => none
  match unguarded with
  | some ts => `([$ts,*])
  | none => `(List.filterMap (fun o => o) [$xs,*])

/-- A rule of a size pool, for `trieBodies`: its constructor, schedule, and whether it recurses. -/
private structure PoolRule where
  ctor : Name
  steps : List ScheduleStep
  sort : ScheduleSort
  isRec : Bool

private instance : Inhabited PoolRule := ⟨{ ctor := .anonymous, steps := [], sort := .CheckerSchedule, isRec := false }⟩

/-- What `trieTerm` needs to compile a trie's leaves. -/
private structure TreeCtx where
  deriveSort : DeriveSort
  rules : Array PoolRule
  compile : PoolRule → TermElabM (TSyntax `term)
  trunc : PoolRule → TermElabM (Option Truncation)
  combinator : Ident
  /-- `specimen.fundep`: a rule's branch with its weight taken as the rule's (`numRecCalls` of the
      full rule), the weight also returned. -/
  armCompiler : Option (PoolRule → Nat → TermElabM (TSyntax `term × TSyntax `term)) := none
  /-- `specimen.fundep`: the steps compiled with `fundepK` as what runs after them. -/
  stepCompiler : Option (List ScheduleStep → TermElabM (TSyntax `term)) := none
  targetInductive : Name := .anonymous

/-- Rule `i` with its steps and conclusion replaced by the leaf-specialized `st` and `os`. -/
private def TreeCtx.leafRule (cx : TreeCtx) (i : Nat) (st : List ScheduleStep) (os : List ConstructorExpr) :
    PoolRule :=
  let r := cx.rules[i]!
  let sort : ScheduleSort := match r.sort with
    | .ProducerSchedule ps _ => .ProducerSchedule ps os
    | other => other
  { r with steps := st, sort }

/-- The paths a coverage trie splits at. -/
private partial def triePaths : PatternCoverage.CoverageTree → List (List Nat)
  | .leaf .. => []
  | .node _ _ path bs => path :: bs.flatMap fun (_, t) => triePaths t

/-- The number of rule entries over all leaves (a rule counts once per leaf it covers). -/
private partial def trieEntries : PatternCoverage.CoverageTree → Nat
  | .leaf _ rs => rs.length
  | .node _ _ _ bs => bs.foldl (fun acc (_, t) => acc + trieEntries t) 0

/-- A string or character literal branch (`"s"`, `'c'`) as a pattern. -/
private def trieLiteral? (n : Name) : Option (TSyntax `term) :=
  match n with
  | .str .anonymous s =>
    if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then
      some ⟨Syntax.mkStrLit ((s.drop 1).dropRight 1).toString⟩
    else if s.startsWith "'" && s.endsWith "'" && s.length == 3 then
      some ⟨Syntax.mkCharLit (s.get ⟨1⟩)⟩
    else none
  | _ => none

/-- Whether `c` is a constructor of a structure-like type: one constructor, no indices, not recursive.
    Lean compiles a match on such a value to projections. -/
private def isStructureCtor (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo ci) => match env.find? ci.induct with
    | some (.inductInfo ii) => ii.ctors.length == 1 && ii.numIndices == 0 && !ii.isRec
    | _ => false
  | _ => false

/-- Matches a rule's pattern `p` at `path` against a leaf's pattern `cp`. Returns `p`'s variables with
    their paths, and the sub-patterns still to match where `cp` leaves a path open. Returns `none` if
    `cp` contradicts `p`, or if `p` goes through a structure's constructor (`isStructureCtor`), where
    the rule's own match is what relates the input to its fields. -/
private partial def trieImplies (env : Environment) (cp : PatternCoverage.CovPattern) (p : Pattern)
    (path : List Nat) : Option (List (Name × List Nat) × List (List Nat × Pattern)) :=
  -- Whether the leaf leaves this position open, so `p` is matched on the field instead.
  let open? : Bool := match cp with | .ctr .. => false | _ => true
  match p with
  | .UnknownPattern u =>
    if env.isConstructor u then
      match cp with
      | .ctr c [] => if c == u then some ([], []) else none
      | _ => if open? && !path.isEmpty then some ([], [(path, p)]) else none
    else some ([(u, path)], [])
  | .CtorPattern c args =>
    match env.find? c with
    | some (.ctorInfo ci) =>
      if isStructureCtor env c then none else
      match cp with
      | .ctr c' subs =>
        if c' != c then none else
        -- A pattern's arguments are the fields, or the parameters followed by the fields.
        let fields := if args.length == ci.numParams + ci.numFields then args.drop ci.numParams else args
        if fields.length != subs.length then none else
        (fields.zip subs).zipIdx.foldl (init := some ([], [])) fun acc ((q, cq), j) => do
          let (a, r) ← acc
          let (b, r') ← trieImplies env cq q (path ++ [j])
          return (a ++ b, r ++ r')
      | _ => if open? && !path.isEmpty then some ([], [(path, p)]) else none
    | _ => none
  | .LitPattern _ => if open? && !path.isEmpty then some ([], [(path, p)]) else none

/-- The variable bound at `path`: an input's own name, or for a field its parent's name with `_t<j>`. -/
private partial def trieVar (argNames : List Name) : List Nat → Name
  | [] => `_root
  | [i] => argNames.getD i (Name.mkSimple s!"arg_{i}")
  | path => Name.mkSimple s!"{trieVar argNames path.dropLast}_t{path.getLast!}"

/-- Specializes a rule to a trie leaf: drops the leading matches the leaf decides and renames the
    variables they bound to the trie's (`trieVar`). Also returns the paths the rule then refers to.
    If some leading match cannot be dropped, the rule is returned unchanged. -/
private def trieStrip (env : Environment) (argNames : List Name) (leafPat : PatternCoverage.CovPattern)
    (steps : List ScheduleStep) (outs : List ConstructorExpr) :
    List ScheduleStep × List ConstructorExpr × List (List Nat) := Id.run do
  let mut st := steps
  let mut os := outs
  let mut need : List (List Nat) := []
  -- Bound variables with their paths: the inputs, then what the dropped matches bind.
  let mut vs : List (List Nat × Name) := argNames.zipIdx.map fun (n, i) => ([i], n)
  -- Set by a leading match the leaf cannot take over: a structure's, or one on a value left open.
  let mut blocked := false
  repeat
    match st with
    | .Match e x p :: rest =>
      let some path := (vs.find? (·.2 == x)).map (·.1) | break
      let some (binds, open_) := trieImplies env (PatternCoverage.patternAtPath leafPat path) p path
        | blocked := true; break
      -- The scrutinee itself is left open: the match stays as it is.
      if open_.any (·.1 == path) then blocked := true; break
      let σl := binds.map fun (v, q) => (v, trieVar argNames q)
      let σ (n : Name) : Name := (σl.lookup n).getD n
      -- What remains: a match on each open field, then the rest of the rule.
      let residual := open_.map fun (q, p') => ScheduleStep.Match e (trieVar argNames q) (Specimen.DeriveTotal.renPat σ p')
      st := residual ++ rest.map (Specimen.DeriveTotal.renStep σ)
      os := os.map (Specimen.DeriveTotal.renCE σ)
      need := need ++ binds.map (·.2) ++ open_.map (·.1)
      vs := vs ++ binds.map (fun (_, q) => (q, trieVar argNames q)) ++ open_.map fun (q, _) => (q, trieVar argNames q)
      -- The residual matches are now the rule's leading matches; stop here.
      unless residual.isEmpty do break
    | _ => break
  -- All or nothing: a blocked rule keeps all its own matches, as in the flat list.
  if blocked then return (steps, outs, [])
  return (st, os, need)

/-- The name a shared branch is bound to: `branch_<ctor>`, with the rule's index appended if another
    rule of the pool has the same short name. -/
private def trieBranch (rules : Array PoolRule) (i : Nat) : Name :=
  let short (n : Name) : String := match n with | .str _ s => s | _ => toString n
  let s := short rules[i]!.ctor
  if (rules.toList.filter fun r => short r.ctor == s).length > 1 then Name.mkSimple s!"branch_{s}_{i}"
  else Name.mkSimple s!"branch_{s}"

/-- The placeholder `TreeCtx.stepCompiler` leaves for what runs after the steps. -/
private def fundepK : Name := `__fundepK

/-- A rule's first `SuchThat` step, the matches and checks before it, and the steps after, with the
    step's outputs renamed `__fd{level}_0, __fd{level}_1, …` there and in the conclusion. -/
private def fundepSplitSteps (level : Nat) (steps : List ScheduleStep) (sort : ScheduleSort) :
    Option (List ScheduleStep × ScheduleStep × List ScheduleStep × ScheduleSort) :=
  let pre := steps.takeWhile fun | .Match .. | .Check .. => true | _ => false
  match steps.drop pre.length with
  | .SuchThat vs src ps :: rest =>
    let σl : List (Name × Name) := vs.zipIdx.map fun ((v, _), i) => (v, Name.mkSimple s!"__fd{level}_{i}")
    let σ (n : Name) : Name := (σl.lookup n).getD n
    let sort := match sort with
      | .ProducerSchedule p os => .ProducerSchedule p (os.map (Specimen.DeriveTotal.renCE σ))
      | o => o
    some (pre, Specimen.DeriveTotal.renStep σ (.SuchThat vs src ps),
      rest.map (Specimen.DeriveTotal.renStep σ), sort)
  | _ => none

/-- A rule's leading `Match`/`Check` steps and first call, with the call's outputs renamed
    (`__fd…`) so that rules naming them differently compare equal, and the steps after. -/
private def fundepSplit (r : PoolRule) :
    Option (List ScheduleStep × ScheduleStep × List ScheduleStep × ScheduleSort) :=
  fundepSplitSteps 0 r.steps r.sort

/-- Replaces the identifier `n` in `stx` by `t`. -/
private def replaceIdent (stx : Syntax) (n : Name) (t : Syntax) : Syntax :=
  stx.replaceM (m := Id) fun s => if s.isIdent && s.getId == n then some t else none

/-- The arms after a shared call, each a rule with the steps it has left, grouped again by their next
    leading checks and call (`fundepSplitSteps` at `level`): a group of two or more runs those once
    and chooses among its arms' remaining steps the same way; an arm alone is compiled as the rule's
    tail. Each arm keeps its rule's weight (`numRecCalls` of the whole rule), a group the sum. -/
private partial def fundepArms (cx : TreeCtx) (level : Nat)
    (arms : List (PoolRule × List ScheduleStep × ScheduleSort)) :
    TermElabM (Array (TSyntax `term × TSyntax `term)) := do
  let some compileArm := cx.armCompiler | throwError "fundepArms: no arm compiler"
  let some compileSteps := cx.stepCompiler | throwError "fundepArms: no step compiler"
  let mut keys : Array (Option (List ScheduleStep × ScheduleStep)) := #[]
  let mut groups : Array (List (PoolRule × List ScheduleStep × ScheduleSort ×
      Option (List ScheduleStep × ScheduleStep × List ScheduleStep × ScheduleSort))) := #[]
  for (r, rest, sort) in arms do
    let sp := fundepSplitSteps level rest sort
    let key := sp.map fun (pre, st, _, _) => (pre, st)
    match key with
    | some k =>
      match keys.findIdx? (· == some k) with
      | some gi => groups := groups.modify gi (· ++ [(r, rest, sort, sp)])
      | none => keys := keys.push key; groups := groups.push [(r, rest, sort, sp)]
    | none => keys := keys.push none; groups := groups.push [(r, rest, sort, sp)]
  let mut out : Array (TSyntax `term × TSyntax `term) := #[]
  for g in groups do
    if g.length ≥ 2 then
      let some (_, _, _, some (pre, st, _, _)) := g.head? | continue
      let sub ← fundepArms cx (level + 1) (g.filterMap fun (r, _, _, sp) =>
        sp.map fun (_, _, rest', sort') => (r, rest', sort'))
      let inner ← `($(cx.combinator) $(← producerListTerm cx.deriveSort (sub.map (·.2))))
      let body ← compileSteps (pre ++ [st])
      let body : TSyntax `term := ⟨replaceIdent body fundepK inner⟩
      let mut w : TSyntax `term := sub[0]!.1
      for x in sub[1:] do w ← `(($w) + ($(x.1)))
      out := out.push (w, ← guardIf cx.deriveSort (pre ++ [st]) (← weightedBranch w body))
    else
      let some (r, rest, sort, _) := g.head? | continue
      let n := Schedules.countSizeConsumingCalls cx.targetInductive r.steps
      let (w, t) ← compileArm { r with steps := rest, sort } n
      out := out.push (w, ← guardIf cx.deriveSort rest t)
  return out

/-- `specimen.fundep`: one branch for rules that start with the same call (`fundepSplit`). It runs
    the call once, then chooses among the rules' remaining steps by their weights, sharing again
    the steps they still have in common (`fundepArms`); its weight is the sum of theirs. -/
private def fundepBranch (cx : TreeCtx) (g : List (PoolRule × List ScheduleStep × ScheduleStep ×
    List ScheduleStep × ScheduleSort)) : TermElabM (TSyntax `term) := do
  let some compileSteps := cx.stepCompiler | throwError "fundepBranch: no step compiler"
  let some (_, pre, st, _, _) := g.head? | throwError "fundepBranch: empty group"
  let sub ← fundepArms cx 1 (g.map fun (r, _, _, rest, sort) => (r, rest, sort))
  let inner ← `($(cx.combinator) $(← producerListTerm cx.deriveSort (sub.map (·.2))))
  let body ← compileSteps (pre ++ [st])
  let body : TSyntax `term := ⟨replaceIdent body fundepK inner⟩
  let mut w : TSyntax `term := sub[0]!.1
  for x in sub[1:] do w ← `(($w) + ($(x.1)))
  guardIf cx.deriveSort (pre ++ [st]) (← weightedBranch w body)

/-- `specimen.fundep`: the rules grouped by their first call (`fundepSplit`), in order of first
    appearance. A rule with no such call, or whose call no other shares, is alone. -/
private def fundepGroups (rs : Array (Nat × PoolRule)) :
    List (List (Nat × PoolRule × Option (List ScheduleStep × ScheduleStep × List ScheduleStep × ScheduleSort))) :=
  Id.run do
    let mut keys : Array (Option (List ScheduleStep × ScheduleStep)) := #[]
    let mut groups : Array (List (Nat × PoolRule × Option _)) := #[]
    for (i, r) in rs do
      let sp := fundepSplit r
      let key := sp.map fun (pre, st, _, _) => (pre, st)
      match key with
      | some k =>
        match keys.findIdx? (· == some k) with
        | some gi => groups := groups.modify gi (· ++ [(i, r, sp)])
        | none => keys := keys.push key; groups := groups.push [(i, r, sp)]
      | none => keys := keys.push none; groups := groups.push [(i, r, sp)]
    return groups.toList

/-- A size pool's body from its rules' coverage trie (`PatternCoverage.coverPatterns`): a `match` at
    each split, on an input or on a field bound by an enclosing match, and at each leaf the sort's
    combinator over the rules covering it, compiled as in the flat list. A leaf omits only the rules
    its pattern refutes, so retrying after a failed branch chooses among the same rules as the flat
    list does. -/
private partial def trieTerm (cx : TreeCtx) (base : Bool) (argNames : List Name)
    (used : List (List Nat)) (extras : Array (TSyntax `term)) (shared : List Nat := []) :
    PatternCoverage.CoverageTree → TermElabM (TSyntax `term)
  | .leaf leafPat ruleNames => do
    let mut out : Array (TSyntax `term) := #[]
    let mut tr : Array Truncation := #[]
    let mut live : Array (Nat × PoolRule) := #[]
    for h : i in [:cx.rules.size] do
      let r0 := cx.rules[i]
      unless ruleNames.contains r0.ctor do continue
      let outs0 := match r0.sort with | .ProducerSchedule _ conc => conc | _ => []
      let (st, os, _) := trieStrip (← getEnv) argNames leafPat r0.steps outs0
      let r := cx.leafRule i st os
      if base && r.isRec then
        if let some t ← cx.trunc r then tr := tr.push t
      else live := live.push (i, r)
    let groups := if cx.armCompiler.isSome && !base then fundepGroups live
      else live.toList.map fun (i, r) => [(i, r, none)]
    for g in groups do
      if g.length ≥ 2 then
        out := out.push (← fundepBranch cx (g.filterMap fun (_, r, sp) => sp.map fun (a, b, c, d) => (r, a, b, c, d)))
        continue
      let some (i, r, _) := g.head? | continue
      -- A rule several leaves share unchanged is bound once, above the trie (`trieBodies`).
      if shared.contains i then out := out.push (← guardIf cx.deriveSort r.steps (mkIdent (trieBranch cx.rules i)))
      else out := out.push (← guardIf cx.deriveSort r.steps (← cx.compile r))
    let ex ← if ← dispatching cx.deriveSort then extras.mapM fun x => `(some $x) else pure extras
    let pool := out ++ (← truncationPool cx.deriveSort tr) ++ ex
    `($(cx.combinator) $(← producerListTerm cx.deriveSort pool))
  | .node _ _ path branches => do
    -- The root is the relation's own application, which does not split.
    if path.isEmpty then
      let [(_, t)] := branches | throwError "matchTrees: a trie whose root splits"
      return ← trieTerm cx base argNames used extras shared t
    let x := trieVar argNames path
    -- The leaf most arms share (if at least two do) becomes a single `_` arm, and a split whose
    -- arms are all that leaf is dropped. Not done when a literal split has its own `_` arm.
    let key (t : PatternCoverage.CoverageTree) : Option (List Name) := match t with
      | .leaf _ rs => some rs
      | _ => none
    let keys := branches.filterMap fun (_, t) => key t
    let dflt? : Option (List Name) :=
      if branches.any (·.1 == `_otherLit) then none else
      keys.foldl (init := none) fun best k =>
        let n := (keys.filter (· == k)).length
        match best with
        | some b => if n > (keys.filter (· == b)).length then some k else best
        | none => if n ≥ 2 then some k else none
    let isDflt (t : PatternCoverage.CoverageTree) : Bool := dflt?.isSome && key t == dflt?
    if let some (_, t) := branches.find? (isDflt ·.2) then
      if branches.all (isDflt ·.2) then return ← trieTerm cx base argNames used extras shared t
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for (c, t) in branches do
      if isDflt t then continue
      if c == `_otherLit then
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $(← trieTerm cx base argNames used extras shared t)))
      else if let some lit := trieLiteral? c then
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $lit => $(← trieTerm cx base argNames used extras shared t)))
      else
        let ci ← getConstInfoCtor c
        let holes ← (List.range ci.numParams).toArray.mapM fun _ => `(_)
        let mut fields : Array (TSyntax `term) := #[]
        for j in [:ci.numFields] do
          let q := path ++ [j]
          if used.contains q then fields := fields.push (← `($(mkIdent (trieVar argNames q)):ident))
          else fields := fields.push (← `(_))
        -- Write `C f…` when the fields are explicit, as the rules do: with `@C _ … f…` the arm's
        -- expected type arrives too late for an output drawn at an abbreviation's unfolding
        -- (`Attr` as `String`).
        let explicitFields ← forallTelescopeReducing ci.type fun xs _ =>
          (xs.extract ci.numParams xs.size).allM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
        let pat ← if explicitFields then `($(mkIdent c) $fields*) else `(@$(mkIdent c) $holes* $fields*)
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr|
          | $pat => $(← trieTerm cx base argNames used extras shared t)))
    if let some (_, t) := branches.find? (isDflt ·.2) then
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $(← trieTerm cx base argNames used extras shared t)))
    `(match $(mkIdent x):ident with $alts:matchAlt*)

/-- The rules `trieStrip` leaves unchanged, one entry per leaf. `trieBodies` binds those that occur
    at least twice once, above the match. -/
private partial def trieShared (env : Environment) (argNames : List Name) (rules : Array PoolRule) :
    PatternCoverage.CoverageTree → List Nat
  | .leaf pat names => (List.range rules.size).filter fun i =>
      let r := rules[i]!
      names.contains r.ctor &&
        let outs := match r.sort with | .ProducerSchedule _ conc => conc | _ => []
        (trieStrip env argNames pat r.steps outs).1.length == r.steps.length
  | .node _ _ _ bs => bs.flatMap fun (_, t) => trieShared env argNames rules t

/-- The paths the rules refer to after `trieStrip`, over all leaves. -/
private partial def trieNeeds (env : Environment) (argNames : List Name) (rules : Array PoolRule) :
    PatternCoverage.CoverageTree → List (List Nat)
  | .leaf pat names => rules.toList.filter (names.contains ·.ctor) |>.flatMap fun r =>
      let outs := match r.sort with | .ProducerSchedule _ conc => conc | _ => []
      (trieStrip env argNames pat r.steps outs).2.2
  | .node _ _ _ bs => bs.flatMap fun (_, t) => trieNeeds env argNames rules t

/-- Collapses into one leaf each split at depth `minDepth` or more that some rule below it does not
    decide (it has a variable there, and would be copied into every arm). The completeness proofs do
    not case on a rule's variables, which such a split would need. -/
private partial def trieDecidedOnly (pats : List (Name × PatternCoverage.CovPattern)) (minDepth : Nat := 0) :
    PatternCoverage.CoverageTree → PatternCoverage.CoverageTree
  | t@(.leaf ..) => t
  | .node pat rules path bs =>
    let below := (PatternCoverage.collectLeaves (.node pat rules path bs)).flatMap (·.2) |>.eraseDups
    let decided := path.length < minDepth || below.all fun r => match pats.lookup r with
      | some rp => match PatternCoverage.patternAtPath rp path with
        | .ctr .. => true
        | _ => false
      | none => false
    if decided then .node pat rules path (bs.map fun (c, t) => (c, trieDecidedOnly pats minDepth t))
    else .leaf pat (pats.filterMap fun (r, _) => if below.contains r then some r else none)

/-- Collapses into one leaf each split on a structure-like type (`isStructureCtor`). Such a split
    decides nothing, and its projections hide from the proof walks that the input is the
    constructor application in the rule's conclusion. -/
private partial def trieNoStructures (env : Environment) (pats : List (Name × PatternCoverage.CovPattern)) :
    PatternCoverage.CoverageTree → PatternCoverage.CoverageTree
  | t@(.leaf ..) => t
  | .node pat rules path bs =>
    let structural := !path.isEmpty && bs.any fun (c, _) => isStructureCtor env c
    if structural then
      let below := (PatternCoverage.collectLeaves (.node pat rules path bs)).flatMap (·.2) |>.eraseDups
      .leaf pat (pats.filterMap fun (r, _) => if below.contains r then some r else none)
    else .node pat rules path (bs.map fun (c, t) => (c, trieNoStructures env pats t))

/-- Under `specimen.matchTrees`, the base and inductive size pools' bodies as coverage tries
    (`trieTerm`), the relation's arguments named `argNames`. `none`, keeping the flat lists, when no
    rule constrains an input or the trie would repeat rules more than `8×` their number. -/
private def trieBodies (rules : Array PoolRule) (deriveSort : DeriveSort) (rel : Name)
    (outputIndices : List Nat) (argNames : List Name)
    (compile : PoolRule → TermElabM (TSyntax `term))
    (trunc : PoolRule → TermElabM (Option Truncation))
    (failsafe? : Option (TSyntax `term))
    (armCompiler : Option (PoolRule → Nat → TermElabM (TSyntax `term × TSyntax `term)) := none)
    (stepCompiler : Option (List ScheduleStep → TermElabM (TSyntax `term)) := none) :
    TermElabM (Option (TSyntax `term × TSyntax `term)) := do
  unless specimen.matchTrees.get (← getOptions) do return none
  let indInfo ← getConstInfoInduct rel
  let mut patterns : List (Name × PatternCoverage.CovPattern) := []
  for r in rules do
    let ci ← getConstInfoCtor r.ctor
    let pat ← forallTelescopeReducing ci.type fun _ concl =>
      PatternCoverage.conclusionToCovPattern rel concl outputIndices indInfo.numParams
    patterns := patterns ++ [(r.ctor, pat)]
  let numArgs := indInfo.numParams + indInfo.numIndices
  let initPat := PatternCoverage.CovPattern.ctr rel ((List.range numArgs).map fun i =>
    if outputIndices.contains i then .output else .wild)
  let tree ← PatternCoverage.coverPatterns patterns initPat
  let tree := trieNoStructures (← getEnv) patterns tree
  -- Undecided splits are collapsed: a checker's everywhere, a producer's below the inputs' top
  -- constructors.
  let tree := trieDecidedOnly patterns (if deriveSort == .Checker then 1 else 2) tree
  let paths := triePaths tree
  if paths.all (·.isEmpty) then return none
  if trieEntries tree > 8 * rules.size then return none
  -- The fields to name: those the trie splits on, and those the stripped rules refer to.
  let used := paths ++ trieNeeds (← getEnv) argNames rules tree
  let combinator ← producerCombinator deriveSort
  let cx : TreeCtx := { deriveSort, rules, compile, trunc, combinator, armCompiler, stepCompiler,
                        targetInductive := rel }
  let extras := match failsafe? with | some f => #[f] | none => #[]
  -- Rules several leaves share are bound once above the match (`let branch_… := …`); a producer's
  -- only under Basalt, where its branches live in the worker's monad.
  let occ := trieShared (← getEnv) argNames rules tree
  let basalt := specimen.emitBasalt.get (← getOptions)
  let shared := if !basalt && !(deriveSort == .Checker || deriveSort == .Theorem) then [] else
    (List.range rules.size).filter fun i => (occ.filter (· == i)).length ≥ 2
  let bind (base : Bool) (body : TSyntax `term) : TermElabM (TSyntax `term) := do
    let mut t := body
    for i in shared.reverse do
      let r := rules[i]!
      if base && r.isRec then continue
      -- A producer's branch is annotated with the worker's monad: a `let` has no expected type, and
      -- a draw at an abbreviation's unfolding (`String` for `Attr`) would fix it wrongly.
      let v ← compile r
      t ← if deriveSort == .Checker || deriveSort == .Theorem then
          `(let $(mkIdent (trieBranch rules i)):ident := $v; $t)
        else `(let $(mkIdent (trieBranch rules i)):ident : Nat × (Unit → $(basaltGenVar) _) := $v; $t)
    return t
  let baseBody ← bind true (← trieTerm cx true argNames used extras (shared.filter fun i => !rules[i]!.isRec) tree)
  let inductiveBody ← bind false (← trieTerm cx false argNames used #[] shared tree)
  return some (baseBody, inductiveBody)

/-- Produces an instance of a typeclass for a constrained producer (either `ArbitrarySizedSuchThat` or `EnumSizedSuchThat`).
    The arguments to this function are:

    - `outputVars` and `outputTypes` are the names & types of the values to be generated,
    - `constrainingInductive` is the inductive predicate constraining the generated values need to satisfy
    - `constrArgs` are the arguments of the inductive predicate
    - `deriveSort` is the sort of function we are deriving (either `.Generator` or `.Enumerator`) -/
def deriveConstrainedProducer
  (_args : Array Expr)
  (outputVars : Array Expr)
  (outputTypes : Array Expr)
  (constrainingInductive : Name)
  (inductiveLevels : List Level)
  (constrArgs : Array Expr)
  (deriveSort : DeriveSort) : TermElabM (TSyntax `command) := do
  -- Determine what sort of producer we're deriving (a `Generator` or an `Enumerator`)
  let producerSort := convertDeriveSortToProducerSort deriveSort

  let inductiveName := constrainingInductive

  -- Find the indices of the output variables in the inductive application.
  -- Identify which argument positions are outputs (to be generated)
  let outputFVars := outputVars.map Expr.fvarId!
  let mut outputIdxs : Array Nat := #[]
  for i in [:constrArgs.size] do
    let arg := constrArgs[i]!
    if arg.isFVar && outputFVars.contains arg.fvarId! then
      outputIdxs := outputIdxs.push i
  if outputIdxs.isEmpty then
    throwError m!"cannot find output indices, try specifying the implicit arguments"

  -- Obtain Lean's `InductiveVal` data structure, which contains metadata about the inductive relation
  let inductiveVal ← getConstInfoInduct inductiveName

  -- Extract the name of each argument. Output positions may not be fvars
  -- (e.g., when the output type depends on fun-bound variables), so use the
  -- output variable's name there.
  let argNames ← constrArgs.mapIdxM
    (fun i (ident : Expr) =>
      if ident.isFVar then
        ident.fvarId!.getUserName
      else if let some outIdx := outputIdxs.findIdx? (· == i) then
        outputVars[outIdx]!.fvarId!.getUserName
      else throwError m!"{ident} is expected to be a variable.")

  -- The output type for code generation — for multiple outputs, use a right-nested product type
  -- Build the output product type (e.g., α × β for two outputs)
  let outputType ← tupleOfListM (throwError "no output types")
    (fun t rest => do
      let u ← Meta.mkFreshLevelMVar
      let v ← Meta.mkFreshLevelMVar
      pure (Lean.mkApp2 (Lean.mkConst ``Prod [u, v]) t rest)) outputTypes.toList

  -- Add the name & type of each argument of the inductive relation to the `LocalContext`
  -- Then, derive `baseProducers` & `inductiveProducers` (the code for the sub-producers
  -- that are invoked when `size = 0` and `size > 0` respectively),
  -- and obtain freshened versions of the output variables / arguments (`freshenedOutputNames`, `freshArgIdents`)
  let (baseProducers, inductiveProducers, freshenedOutputNames, freshArgIdents, localCtx) ←
  -- Freshen argument names to avoid capture, then derive schedules per constructor
    withArrowTypeArgsDND inductiveVal.type argNames (fun _ => do
      let mut localCtx ← getLCtx
      let mut freshUnknowns := #[]
      -- For each constructor: derive schedule → compile to MExp → emit TSyntax term

      -- For each arg to the inductive relation (as specified to the user),
      -- create a fresh name (to avoid clashing with names that may appear in constructors
      -- of the inductive relation). Note that this requires updating the `LocalContext`.
      for argName in argNames do
        let freshArgName := localCtx.getUnusedName argName
        localCtx := localCtx.renameUserName argName freshArgName
        freshUnknowns := freshUnknowns.push freshArgName

      -- Since the outputs also appear as arguments to the inductive relation,
      -- we also need to freshen their names
      let freshenedOutputNames := outputIdxs.map (fun idx => freshUnknowns[idx]!)

      -- Each argument to the inductive relation (except those at output indices)
      -- is treated as an input
      let freshenedInputNamesExcludingOutput := freshUnknowns.toList.filter
        (fun n => freshenedOutputNames.toList.all (· != n))

      -- Build the list of (outputName, outputType, outputIndex) triples
      let outputNamesTypesIndices : List (Name × Expr × Nat) :=
        (List.range outputIdxs.size).map (fun i =>
          (freshenedOutputNames[i]!, outputTypes[i]!, outputIdxs[i]!))

      let mut nonRecursiveProducers := #[]
      let mut recursiveProducers := #[]
      let mut truncationProducers := #[]

      let freshFuelPrimeName := localCtx.getUnusedName `fuel'
      let freshSizePrimeName := localCtx.getUnusedName `size'
      let freshSize' := mkIdent freshSizePrimeName

      -- Compute the freshened recursive function name early,
      -- so it can be threaded through schedule derivation and MExp compilation.
      -- This must match the name used by `mkConstrainedProducerTypeClassInstance`.
      let freshRecFnName := localCtx.getUnusedName (match deriveSort with
        | .Generator => `aux_arb
        | .Enumerator => `aux_enum
        | _ => `aux_dec)

      -- === Scoring integration ===
      -- Each constructor gets a runtime weight that controls how often it's chosen by
      -- the backtracking combinator for this derive sort. The weight depends on:
      --   1. The constructor's "badness" (a [0,1] float from the active ScorerBundle's
      --      `scoreBadness` — its meaning depends on the scoring strategy, e.g. check
      --      count, density category, or worst-leaf penalty).
      --   2. Whether it's recursive (rec ctors need size-dependent weighting to control
      --      termination probability).
      --   3. The current size parameter and the base/rec constructor counts.
      -- The active weight function (e.g. defaultCtorWeight, scoreAwareCtorWeight) maps
      -- these inputs to a Nat weight used by the backtracking combinator at runtime.
      -- Users can define and register custom weight functions in their own files — see
      -- README.md and the docstring on `CtorWeightFn` in Scoring.lean.
      let weightEntry ← Scoring.getActiveWeightFn
      let weightFnIdent := mkIdent weightEntry.leanName
      let modifierEntry ← Scoring.getActiveWeightModifier
      let modifierIdent : Option Ident := modifierEntry.map (fun e => mkIdent e.leanName)
      let outputIndicesLit := Lean.quote outputIdxs.toList
      let deriveSortLit ← match deriveSort with
        | .Generator => `(Schedules.DeriveSort.Generator)
        | .Enumerator => `(Schedules.DeriveSort.Enumerator)
        | .Checker => `(Schedules.DeriveSort.Checker)
        | .Theorem => `(Schedules.DeriveSort.Theorem)

      -- Pre-count base vs recursive constructors for the weight function
      let mut numBaseCtors := 0
      let mut numRecCtors := 0
      for ctorName in inductiveVal.ctors do
        if ← isConstructorRecursive inductiveName ctorName then
          numRecCtors := numRecCtors + 1
        else
          numBaseCtors := numBaseCtors + 1
      let numBaseLit := Syntax.mkNumLit (toString numBaseCtors)
      let numRecLit := Syntax.mkNumLit (toString numRecCtors)

      let mut requiredInstances := #[]
      for ctorName in inductiveVal.ctors do
        let resultOption ← (UnifyM.runInMetaM
          (getProducerScheduleForInductiveConstructor inductiveName ctorName outputNamesTypesIndices
            freshenedInputNamesExcludingOutput freshUnknowns deriveSort localCtx freshRecFnName)
            emptyUnifyState)
        match resultOption with
        | some result =>
          let schedule := result.schedule
          let (subProducer, instances) ← StateT.run (s := #[]) (do
            let mexp ← MExp.scheduleToMExp schedule (.MId `size) (.MId `initSize) outputType (fuelPrimeName := freshFuelPrimeName) (sizePrimeName := freshSizePrimeName) (targetInductive := inductiveName)
            MExp.mexpToTSyntax mexp deriveSort)

          requiredInstances := requiredInstances ++ instances

          let isRecursive ← isConstructorRecursive inductiveName ctorName
          let ctorNameLit := Lean.quote ctorName
          -- Number of size-consuming (recursive / same-inductive) calls in this schedule.
          let numRecCallsLit := Syntax.mkNumLit (toString (Schedules.countSizeConsumingCalls inductiveName schedule.1))

          if isRecursive then
            let subProducerTerm ←
              match producerSort with
              | .Generator =>
                let args : Array (TSyntax `term) :=
                  #[ctorNameLit, outputIndicesLit, deriveSortLit, (← `(0)), (← `(true)), freshSize',
                     numBaseLit, numRecLit, numRecCallsLit]
                let finalWeight ← foldedWeight weightFnIdent modifierIdent args freshSizePrimeName
                weightedBranch finalWeight subProducer
              | .Enumerator => enumeratorBranch subProducer
            recursiveProducers := recursiveProducers.push (← guardIf deriveSort schedule.1 subProducerTerm)
            if let some t ← truncationBranch deriveSort schedule.1 outputType freshFuelPrimeName inductiveName then
              truncationProducers := truncationProducers.push t
          else
            let subGeneratorTerm ←
              match producerSort with
              | .Generator =>
                let args : Array (TSyntax `term) :=
                  #[ctorNameLit, outputIndicesLit, deriveSortLit, (← `(0)), (← `(false)), (← `(0)),
                     numBaseLit, numRecLit, numRecCallsLit]
                let finalWeight ← foldedWeight weightFnIdent modifierIdent args freshSizePrimeName
                weightedBranch finalWeight subProducer
              | .Enumerator => enumeratorBranch subProducer
            nonRecursiveProducers := nonRecursiveProducers.push (← guardIf deriveSort schedule.1 subGeneratorTerm)

        | none => throwError m!"Unable to derive producer schedule for constructor {ctorName}"

      if (not requiredInstances.isEmpty) then
        let deduplicatedInstances := List.eraseDups requiredInstances.toList
        trace[plausible.deriving.arbitrary]  m!"Required typeclass instances (please derive these first if they aren't already defined):\n{deduplicatedInstances}"

      if nonRecursiveProducers.isEmpty && recursiveProducers.isEmpty then
        throwError "Cannot derive constrained producer for '{inductiveName}': no constructor schedules were generated"
      if nonRecursiveProducers.isEmpty then
        throwError "Cannot derive constrained producer for '{inductiveName}': all constructors are recursive (no finite base case)"

      -- Collect all the base / inductive producers into two Lean list terms
      -- Base producers are invoked when `size = 0`, inductive producers are invoked when `size > 0`
      let baseProducers ← producerListTerm deriveSort (nonRecursiveProducers ++ (← truncationPool deriveSort truncationProducers))
      let inductiveProducers ← producerListTerm deriveSort (nonRecursiveProducers ++ recursiveProducers)

      return (baseProducers, inductiveProducers, freshenedOutputNames, Lean.mkIdent <$> freshUnknowns, localCtx))

  -- Create an instance of the appropriate producer typeclass
  mkConstrainedProducerTypeClassInstance baseProducers inductiveProducers
    constrainingInductive inductiveLevels freshArgIdents freshenedOutputNames.toList
    outputTypes.toList producerSort localCtx

/-- Compile a schedule to a weighted sub-producer term. Handles the common pattern of:
    schedule → MExp → TSyntax, then wrapping with the weight function for the backtracking
    combinator. Returns the compiled term and whether it should go in the recursive bucket. -/
private def compileWeightedProducer
    (schedule : List ScheduleStep × ScheduleSort)
    (outputType : Expr) (deriveSort : DeriveSort)
    (fuelPrimeName sizePrimeName targetInductive : Name)
    (weightFnIdent : Ident) (modifierIdent : Option Ident)
    (ctorName : Name) (outputIndices : List Nat)
    (badness : Float) (isRecursive : Bool)
    (freshSize' numBaseLit numRecLit : TSyntax `term)
    (inInductivePool : Bool := false)
    (numRecCallsOverride : Option Nat := none)
    (weightSink : Option (IO.Ref (Array (TSyntax `term))) := none) : TermElabM (TSyntax `term) := do
  let (subProducer, _) ← StateT.run (s := #[]) (do
    let mexp ← MExp.scheduleToMExp schedule (.MId `size) (.MId `initSize) outputType
      (fuelPrimeName := fuelPrimeName) (sizePrimeName := sizePrimeName) (targetInductive := targetInductive)
    MExp.mexpToTSyntax mexp deriveSort)
  -- Bake badness as a per-mille `Nat` literal (host-side conversion) so the emitted
  -- weight application reduces in the kernel; see `Scoring.scaleBadness`.
  let badnessLit := Syntax.mkNumLit (toString (Scoring.scaleBadness badness))
  let ctorNameLit := Lean.quote ctorName
  let outputIndicesLit := Lean.quote outputIndices
  -- Number of size-consuming (recursive / same-inductive) calls in this schedule.
  let numRecCallsLit := Syntax.mkNumLit (toString (numRecCallsOverride.getD
    (Schedules.countSizeConsumingCalls targetInductive schedule.1)))
  let deriveSortLit ← match deriveSort with
    | .Generator => `(Schedules.DeriveSort.Generator)
    | .Enumerator => `(Schedules.DeriveSort.Enumerator)
    | .Checker => `(Schedules.DeriveSort.Checker)
    | .Theorem => `(Schedules.DeriveSort.Theorem)
  match deriveSort with
  | .Generator =>
    -- A base rule's copy in the size-0 pool is weighed at size 0 (`size'` is not bound there); its
    -- copy in the inductive pool at the pool's size, like the recursive rules beside it. The two fold
    -- to the same literal when the weight ignores the size of base rules, as the built-in ones do.
    let isRecLit ← if isRecursive then `(true) else `(false)
    let sizeArg ← if isRecursive || inInductivePool then pure freshSize' else `(0)
    let args : Array (TSyntax `term) :=
      #[ctorNameLit, outputIndicesLit, deriveSortLit, badnessLit, isRecLit, sizeArg,
         numBaseLit, numRecLit, numRecCallsLit]
    let finalWeight ← foldedWeight weightFnIdent modifierIdent args sizePrimeName
    if let some r := weightSink then r.modify (·.push finalWeight)
    weightedBranch finalWeight subProducer
  | .Enumerator => enumeratorBranch subProducer
  | .Checker | .Theorem => `(fun (_ : Unit) => $subProducer)

/-- Walk a ConstructorExpr tree and collect which type params it references. -/
def extractTypeParamRefs (typeParams : Std.HashSet Name) : ConstructorExpr → Std.HashSet Name
  | .Unknown n => if typeParams.contains n then Std.HashSet.ofList [n] else {}
  | .Ctor _ args | .TyCtor _ args | .FuncApp _ args =>
    args.foldl (fun acc a => acc.union (extractTypeParamRefs typeParams a)) {}
  | .Lit _ | .CSort _ | .Hole => {}

/-- Synthesize `[tcName type]` for a compound type and extract what constraints the
    instance requires on Sort-typed params. Used for external deps (already in env). -/
private partial def synthExternalConstraints (indName : Name) (args : List ConstructorExpr)
    (typeParamNames : Array Name) (tcName : Name)
    (outputVarNames : List Name := []) (touched : Bool := false) : TermElabM (Array Name) := do
  let depIndInfo ← try getConstInfoInduct indName
    catch _ =>
      if typeParamNames.contains indName then
        match tcName with
        | ``Plausible.Arbitrary => return #[``Plausible.Arbitrary]
        | ``Enum => return #[``Enum]
        | _ => return #[]
      return #[]
  let depArgTypes ← getComponentsOfArrowType depIndInfo.type
  let depArgTypes := depArgTypes.pop
  -- (`touched`: the caller saw a type parameter in an output's type, which the arguments need not
  -- show, an implicit argument's being elided)
  let mut touches := touched
  for i in [:args.length] do
    match args[i]! with
    | .Unknown varName =>
      if typeParamNames.contains varName then
        if let some argTy := depArgTypes[i]? then
          if argTy.isSort then touches := true
    | _ => pure ()
  if !touches then return #[]
  Meta.withNewMCtxDepth do
    -- (the Basalt classes are over `Type`: asked of them, the relation's universes are those that
    -- make its type arguments `Type`s)
    let basaltClass := tcName == `BacktrackGenFor || tcName == `EnumFor
    let indLevels ← depIndInfo.levelParams.mapM (fun _ => do
      if basaltClass then pure (Level.succ .zero) else
      let lv ← Meta.mkFreshLevelMVar; pure (.succ lv))
    let numArgs := depArgTypes.size
    let outputIndices := computeOutputIndices args outputVarNames
    let rec buildSynth (idx : Nat) (t : Expr) (fvars : Array Expr) (instIdx : Nat)
        : TermElabM (Array Name) :=
      if idx >= numArgs then do
        let body := mkAppN (.const indName indLevels) fvars
        let instTy ←
          if tcName == ``DecOpt then
            mkAppM tcName #[body]
          else if tcName == ``Plausible.Arbitrary || tcName == ``Enum then
            -- For base-type generation: just synthesize the class on the full applied type
            mkAppM tcName #[body]
          else
            -- ArbitrarySizedSuchThat / EnumSizedSuchThat: need predicate form
            let outputFVars := outputIndices.filterMap (fun i => fvars[i]?)
            if outputFVars.isEmpty then mkAppM tcName #[body]
            else
              let outputTypes ← outputFVars.mapM (fun e => inferType e)
              let outType ← tupleOfListM (throwError "empty")
                (fun t' rest => do
                  let u ← if basaltClass then pure Level.zero else Meta.mkFreshLevelMVar
                  let v ← if basaltClass then pure Level.zero else Meta.mkFreshLevelMVar
                  pure (Lean.mkApp2 (Lean.mkConst ``Prod [u, v]) t' rest)) outputTypes
              withLocalDecl `x .default outType fun xFvar => do
                let mut projections : Array Expr := #[]
                let mut currentExpr := xFvar
                for i in [:outputFVars.length] do
                  if outputFVars.length == 1 then projections := projections.push currentExpr
                  else if i < outputFVars.length - 1 then
                    projections := projections.push (.proj ``Prod 0 currentExpr)
                    currentExpr := .proj ``Prod 1 currentExpr
                  else projections := projections.push currentExpr
                let mut finalArgs : Array Expr := #[]
                let mut oi := 0
                for i in [:numArgs] do
                  if i ∈ outputIndices then
                    finalArgs := finalArgs.push projections[oi]!
                    oi := oi + 1
                  else
                    finalArgs := finalArgs.push fvars[i]!
                let predBody := mkAppN (.const indName indLevels) finalArgs
                let pred ← mkLambdaFVars #[xFvar] predBody
                mkAppM tcName #[outType, pred]
        match ← Meta.synthInstance? instTy with
        | some inst =>
          -- Get the actual constant name of the instance to inspect its global type
          let instConst := inst.getAppFn
          let mut cs : Array Name := #[]
          if let some constName := instConst.constName? then
            if let some cinfo := (← getEnv).find? constName then
              let mut ty := cinfo.type
              while ty.isForall do
                if ty.bindingInfo! == .instImplicit then
                  let domain := ty.bindingDomain!
                  if let some cn := domain.getAppFn.constName? then
                    if !cs.contains cn then
                      cs := cs.push cn
                ty := ty.bindingBody!
          let mut ty := instTy
          while ty.isForall do
            if ty.bindingInfo! == .instImplicit then
              let domain := ty.bindingDomain!
              if let some cn := domain.getAppFn.constName? then
                if !cs.contains cn then
                  cs := cs.push cn
            ty := ty.bindingBody!
          return cs
        | none =>
          return #[]
      else do
        let argTy := (← inferType t).bindingDomain!
        let name := Name.mkSimple s!"arg_{idx}"
        let bi := if argTy.isSort then BinderInfo.implicit else .default
        withLocalDecl name bi argTy fun fv => do
          if argTy.isSort then
            let enumTy ← mkAppM ``Enum #[fv]
            let arbTy ← mkAppM ``Plausible.Arbitrary #[fv]
            let decEqTy ← mkAppM ``DecidableEq #[fv]
            withLocalDecl (Name.mkSimple s!"inst_enum_{instIdx}") .instImplicit enumTy fun _ =>
            withLocalDecl (Name.mkSimple s!"inst_arb_{instIdx}") .instImplicit arbTy fun _ =>
            withLocalDecl (Name.mkSimple s!"inst_deceq_{instIdx}") .instImplicit decEqTy fun _ =>
              -- the Basalt class too, which the Basalt instances (`BacktrackGenFor`, `EnumFor`) ask
              -- for, on a type parameter that is a `Type`
              if basaltClass then do
                let bArbTy ← mkAppM (Name.mkStr2 "Basalt" "ArbitrarySized") #[fv]
                withLocalDecl (Name.mkSimple s!"inst_barb_{instIdx}") .instImplicit bArbTy fun _ =>
                  buildSynth (idx + 1) (.app t fv) (fvars.push fv) (instIdx + 1)
              else buildSynth (idx + 1) (.app t fv) (fvars.push fv) (instIdx + 1)
          else
            buildSynth (idx + 1) (.app t fv) (fvars.push fv) instIdx
    try buildSynth 0 (.const indName indLevels) #[] 0
    catch _ => pure #[]

/-- The output argument positions of `key` that some rule of `scheds` fills with a value built from a
    free draw. Tracking each position separately means that a call to another relation taints only the outputs at the positions its mode invents.
    A mode not derived yet, or served by an existing instance, is taken to invent nothing. -/
def schedulesInventedOutputIdxs (memo : Std.HashMap SpecKey MemoEntry) (key : SpecKey)
    (scheds : List (Name × Schedule)) : List Nat :=
  let perSched := scheds.map fun (_, (steps, sort)) =>
    let outs := match sort with | .ProducerSchedule _ conc => conc | _ => []
    let invented := steps.foldl (init := ({} : Std.HashSet Name)) fun acc st => match st with
      | .Unconstrained n _ _ => acc.insert n
      | .Match _ n p => if acc.contains n then (MExp.patternVars p).foldl (·.insert ·) acc else acc
      | .SuchThat vs (.NonRec (rel, args)) ps =>
        if rel == key.inductiveName then acc else
        let outIdxs := vs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let ds := match ps with | .Generator => DeriveSort.Generator | .Enumerator => .Enumerator
        let bad := match memo[({ inductiveName := rel, outputIndices := outIdxs, deriveSort := ds } : SpecKey)]? with
          | some (.done d) => d.inventedOutputIdxs
          | _ => []
        vs.foldl (fun a (n, _) =>
          match args.findIdx? (fun x => match x with | .Unknown v => v == n | _ => false) with
          | some i => if bad.contains i then a.insert n else a
          | none => a) acc
      | _ => acc
    (outs.zip key.outputIndices).filterMap fun (o, i) =>
      if (varsInConstructorExpr o).any invented.contains then some i else none
  (perSched.flatten).eraseDups

/-- A spec's type-class requirements: each class paired with the argument position of the type
    parameter it constrains. -/
abbrev ParamConstraints := Array (Name × Nat)

/-- Compute constraints for a single spec given a map of already-computed dep constraints.
    `depConstraintMap` contains constraints for internal deps (specs in the same derive_mutual).
    For external deps (not in the map), uses synthesis to discover constraints.

    `siblingConstraints` is used for mutual-block fixed-point: the current iteration's
    constraints for sibling specs in the same SCC. Pass `none` for non-mutual specs. -/
def computeSpecConstraints (indSched : InductiveSchedule)
    (typeParamNames : Array Name) (ownDeriveSort : DeriveSort)
    (depConstraintMap : Std.HashMap SpecKey ParamConstraints)
    (siblingConstraints : Option (Std.HashMap SpecKey ParamConstraints) := none)
    : TermElabM ParamConstraints := do
  if typeParamNames.isEmpty then return #[]
  let typeParamSet := Std.HashSet.ofArray typeParamNames
  let mut constraints : Std.HashSet (Name × Nat) := {}
  let posOf (n : Name) : Option Nat := indSched.argNames.idxOf? n
  -- Each class on each type parameter in `refs`.
  let onRefs (cs : Array Name) (refs : Std.HashSet Name) : Array (Name × Nat) :=
    cs.flatMap fun c => refs.toArray.filterMap fun n => (posOf n).map (c, ·)
  -- A callee's constraints, moved onto the type parameters its argument at that position mentions.
  let through (depCs : ParamConstraints) (args : List ConstructorExpr) : Array (Name × Nat) :=
    depCs.flatMap fun (c, i) => match args[i]? with
      | some a => onRefs #[c] (extractTypeParamRefs typeParamSet a)
      | none => #[]
  let allScheds := indSched.baseSchedules ++ indSched.recSchedules
  let allSteps := allScheds.flatMap (fun (_, (steps, _)) => steps)
  for step in allSteps do
    match step with
    | .Unconstrained _ (.NonRec (indName, args)) ps =>
      -- Under Basalt this becomes an instance *binder* on the emitted declaration, whose body calls
      -- `Basalt.ArbitrarySized.arbitrarySized` on the parameter, so the binder is that class. A
      -- `Plausible.Arbitrary` binder would leave the call unsatisfiable, and the error would name the
      -- body's class, reading as a missing user instance rather than a wrong binder.
      -- A derived enumerator is on the Basalt path as a generator is; a checker is not, and reads its
      -- enumerators through `Enum`.
      let emitBasalt := Lean.Option.get (← getOptions) specimen.emitBasalt
      let tcName := match ps with
        | .Generator =>
          if emitBasalt then Name.mkStr2 "Basalt" "ArbitrarySized" else ``Plausible.Arbitrary
        | .Enumerator =>
          if emitBasalt && ownDeriveSort == .Enumerator then Name.mkStr2 "Basalt" "ArbitrarySized"
          else ``Enum
      -- Check if any type param is referenced (directly or nested)
      let refs := args.foldl (fun acc a => acc.union (extractTypeParamRefs typeParamSet a)) ({} : Std.HashSet Name)
      if indName == tcName then
        pure ()  -- shouldn't happen, but guard
      else if typeParamNames.contains indName then
        -- Bare type param: add own-sort class directly
        for x in onRefs #[tcName] (Std.HashSet.ofList [indName]) do constraints := constraints.insert x
      else if !refs.isEmpty then
        -- Compound type containing type params: synthesize the requirements, placed on the
        -- parameters it mentions.
        let found ← synthExternalConstraints indName args typeParamNames tcName
        for x in onRefs found refs do constraints := constraints.insert x
    | .Unconstrained _ (.Rec ..) _ => pure ()
    | .Unconstrained _ (.MutRec sibName sargs) _ =>
      if let some sibs := siblingConstraints then
        let sibKey : SpecKey := { inductiveName := sibName, outputIndices := [], deriveSort := ownDeriveSort }
        if let some sibCs := sibs[sibKey]? then
          for x in through sibCs sargs do constraints := constraints.insert x
    | .Check (.NonRec (indName, args)) _ =>
      let refs := args.foldl (fun acc a => acc.union (extractTypeParamRefs typeParamSet a)) ({} : Std.HashSet Name)
      if !refs.isEmpty then
        -- Eq/Ne checks require DecidableEq on the type param
        if indName == ``Eq || indName == ``Ne then
          for x in onRefs #[``DecidableEq] refs do constraints := constraints.insert x
        else
          -- Look up dep constraints from our map first (internal dep)
          let depKey : SpecKey := { inductiveName := indName, outputIndices := [], deriveSort := .Checker }
          match depConstraintMap[depKey]? with
          | some depCs => for x in through depCs args do constraints := constraints.insert x
          | none =>
            -- Check sibling constraints (mutual block)
            let fromSibling := siblingConstraints.bind (·[depKey]?)
            match fromSibling with
            | some depCs => for x in through depCs args do constraints := constraints.insert x
            | none =>
              -- External dep: use synthesis
              let found ← synthExternalConstraints indName args typeParamNames ``DecOpt
              if found.isEmpty then
                -- Synthesis failed; fall back to checker defaults
                for x in onRefs #[``Enum, ``DecidableEq] refs do constraints := constraints.insert x
              else
                for x in onRefs found refs do constraints := constraints.insert x
    | .Check (.Rec ..) _ => pure ()
    | .Check (.MutRec sibName sargs) _ =>
      if let some sibs := siblingConstraints then
        let sibKey : SpecKey := { inductiveName := sibName, outputIndices := [], deriveSort := .Checker }
        if let some sibCs := sibs[sibKey]? then
          for x in through sibCs sargs do constraints := constraints.insert x
    | .SuchThat vs (.NonRec (indName, args)) ps =>
      -- the type parameters the step's arguments mention, and those its outputs' types do: an output
      -- of a type parameter's type may show it nowhere else (`a = b` has it only as `Eq`'s implicit
      -- argument), and its producer then needs that parameter's classes all the same
      let outTyRefs := vs.foldl (fun acc (_, t?) => match t? with
        | some t => acc.union (extractTypeParamRefs typeParamSet t)
        | none => acc) ({} : Std.HashSet Name)
      let refs := args.foldl (fun acc a => acc.union (extractTypeParamRefs typeParamSet a)) outTyRefs
      if !refs.isEmpty then
        let ds := match ps with | .Generator => DeriveSort.Generator | .Enumerator => .Enumerator
        let outputIndices := computeOutputIndices args
          ((match step with | .SuchThat vs _ _ => vs.map Prod.fst | _ => []))
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIndices, deriveSort := ds }
        -- A dependency's own constraints, if it is derived here. None recorded is no answer where an
        -- output's type shows a type parameter the arguments do not (`Eq` producing an equal pair,
        -- which an existing instance serves): the instance's are synthesized then, as for one not
        -- derived here.
        let known := (depConstraintMap[depKey]? <|> siblingConstraints.bind (·[depKey]?)).filter
          fun cs => !cs.isEmpty || outTyRefs.isEmpty
        match known with
        | some depCs =>
          for x in through depCs args do constraints := constraints.insert x
          -- A parameter that only an output's type mentions gets the callee's classes too.
          for x in onRefs (depCs.map (·.1)) outTyRefs do constraints := constraints.insert x
        | none =>
          do
            let tcName := match ps with
              | .Generator => ``ArbitrarySizedSuchThat
              | .Enumerator => ``EnumSizedSuchThat
            let outNames := match step with | .SuchThat vs _ _ => vs.map Prod.fst | _ => []
            -- Under Basalt the producer called is the Basalt class's instance, whose instance
            -- arguments (`Basalt.ArbitrarySized α`, for a pair constrained equal) are the ones the
            -- emitted declaration must bind: that class asked first, the Plausible one only if it
            -- finds nothing (a producer reached through the bridge)
            let emitBasalt := Lean.Option.get (← getOptions) specimen.emitBasalt
            let basaltTc : Option Name := if !emitBasalt then none else match ps with
              | .Generator => some `BacktrackGenFor
              | .Enumerator => some `EnumFor
            let touched := !outTyRefs.isEmpty
            let found ← match basaltTc with
              | some tc => do
                let f ← synthExternalConstraints indName args typeParamNames tc outNames touched
                if f.isEmpty then synthExternalConstraints indName args typeParamNames tcName outNames touched
                else pure f
              | none => synthExternalConstraints indName args typeParamNames tcName outNames touched
            for x in onRefs found refs do constraints := constraints.insert x
    | .SuchThat _ (.Rec ..) _ => pure ()
    | .SuchThat _ (.MutRec sibName sargs) _ =>
      if let some sibs := siblingConstraints then
        let sibKey : SpecKey := { inductiveName := sibName, outputIndices := [], deriveSort := ownDeriveSort }
        if let some sibCs := sibs[sibKey]? then
          for x in through sibCs sargs do constraints := constraints.insert x
    | _ => pure ()
  return constraints.toArray

/-- Bottom-up constraint propagation across all specs in a derive_mutual call.
    Components are in topological order (leaves first), so when we process a spec,
    all its non-mutual deps already have their constraints computed.
    For mutual blocks, uses fixed-point iteration until stable. -/
def propagateConstraints (components : List (List SpecKey))
    (memo : Std.HashMap SpecKey MemoEntry) : TermElabM (Std.HashMap SpecKey ParamConstraints) := do
  let mut result : Std.HashMap SpecKey ParamConstraints := {}
  for comp in components do
    if comp.length == 1 then
      -- Single-spec component: compute directly using already-computed dep constraints
      let key := comp.head!
      match memo[key]? with
      | some (.done indSched) =>
        if indSched.alreadyExists then
          result := result.insert key #[]
        else
          let indInfo ← getConstInfoInduct key.inductiveName
          let argTypes ← getComponentsOfArrowType indInfo.type
          let argTypes := argTypes.pop
          let argNames := indSched.argNames
          let typeParamNames := (List.range argTypes.size).filterMap fun i =>
            if let some ty := argTypes[i]? then
              if ty.isSort then argNames[i]? else none
            else none
          let cs ← computeSpecConstraints indSched typeParamNames.toArray key.deriveSort result
          result := result.insert key cs
      | _ => result := result.insert key #[]
    else
      -- Mutual block: fixed-point iteration
      let mut sibMap : Std.HashMap SpecKey ParamConstraints := {}
      for key in comp do sibMap := sibMap.insert key #[]
      let mut changed := true
      while changed do
        changed := false
        for key in comp do
          match memo[key]? with
          | some (.done indSched) =>
            if indSched.alreadyExists then continue
            let indInfo ← getConstInfoInduct key.inductiveName
            let argTypes ← getComponentsOfArrowType indInfo.type
            let argTypes := argTypes.pop
            let argNames := indSched.argNames
            let typeParamNames := (List.range argTypes.size).filterMap fun i =>
              if let some ty := argTypes[i]? then
                if ty.isSort then argNames[i]? else none
              else none
            let cs ← computeSpecConstraints indSched typeParamNames.toArray key.deriveSort result (some sibMap)
            if cs != (sibMap[key]?.getD #[]) then
              changed := true
              sibMap := sibMap.insert key cs
          | _ => pure ()
      -- Copy converged sibling constraints into result
      for (key, cs) in sibMap.toList do
        result := result.insert key cs
  return result

/-- Compiles an InductiveSchedule from the memo into (def, instance) commands.
    Uses the pre-derived schedules directly (no re-derivation).
    `siblings` is the list of specs in the same mutual block (for rewriting to Source.MutRec). -/
def compileInductiveSchedule (indSched : InductiveSchedule)
    (globalName : Name) (siblings : List (Name × List Nat × Name × DeriveSort))
    (requiredConstraints : Option ParamConstraints := none)
    : TermElabM (TSyntax `command × TSyntax `command) := do
  let key := indSched.key
  let indInfo ← getConstInfoInduct key.inductiveName
  let indLevels := indInfo.levelParams.map (Level.param ·)
  -- Get arg types using getCorrectTypes (handles dependent types like Eq's α correctly)
  let numArgs := (← getComponentsOfArrowType indInfo.type).size - 1
  let argNames := (List.range numArgs).map (fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}"))
  let argNameTypes : Array (Name × Expr) := Id.run do
    let mut r := #[]
    for i in [:numArgs] do
      r := r.push (argNames.getD i `x, mkSort .zero)  -- placeholder types
    r
  -- Create fvars with placeholder types, then fix with getCorrectTypes
  withLocalDeclsDND argNameTypes fun allFVars => do
  let argTypesLive ← getCorrectTypes allFVars key.inductiveName indLevels
  do
    -- Filter out Sort-typed positions from outputs (those are type params, handled by instance binders)
    let outputIndicesNonSort := key.outputIndices.filter (fun i =>
      match argTypesLive[i]? with | some ty => !ty.isSort | none => true)
    let outputTypes := outputIndicesNonSort.filterMap (fun i => argTypesLive[i]?)
    -- Compile each constructor schedule to a sub-producer term
    let outputType ← if key.deriveSort == .Checker then
        pure (Lean.mkConst ``Bool)
      else
        tupleOfListM (throwError "no output types")
          (fun t rest => do
            let u ← Meta.mkFreshLevelMVar
            let v ← Meta.mkFreshLevelMVar
            pure (Lean.mkApp2 (Lean.mkConst ``Prod [u, v]) t rest)) outputTypes
    let producerSort := convertDeriveSortToProducerSort key.deriveSort
    let freshFuelPrimeName := `fuel'
    let freshSizePrimeName := `size'
    let mut nonRecursiveProducers : Array (TSyntax `term) := #[]
    -- The same rules, weighed for the inductive pool.
    let mut nonRecursiveInductive : Array (TSyntax `term) := #[]
    let mut recursiveProducers : Array (TSyntax `term) := #[]
    let mut truncationProducers : Array Truncation := #[]
    let freshSize' := Lean.mkIdent freshSizePrimeName
    -- Helper: rewrite Source.Rec to use globalName + rewrite sibling calls
    let rewriteSchedule := fun (steps : List ScheduleStep) =>
      let mutRewritten := rewriteMutualCalls steps siblings
      -- Also rewrite Source.Rec (self-recursive) to use globalName
      mutRewritten.map fun step =>
        match step with
        | .Unconstrained v (.Rec _ args) ps => .Unconstrained v (.Rec globalName args) ps
        | .SuchThat vs (.Rec _ args) ps => .SuchThat vs (.Rec globalName args) ps
        | .Check (.Rec _ args) pol => .Check (.Rec globalName args) pol
        | other => other
    -- Constructors with expensive schedules (many checks, low density) should be
    -- attempted less often at runtime to avoid wasted backtracking. We use the
    -- per-constructor score from schedule search to bias the backtracking combinator's
    -- weights accordingly. Base constructors with mutual calls are treated as recursive
    -- because they still consume fuel.
    let weightEntry ← Scoring.getActiveWeightFn
    let weightFnIdent := mkIdent weightEntry.leanName
    let modifierEntry ← Scoring.getActiveWeightModifier
    let modifierIdent : Option Ident := modifierEntry.map (fun e => mkIdent e.leanName)
    let bundle ← Scoring.getActiveScorerBundle
    let lookupCtorBadness (ctorName : Name) : Float :=
      match indSched.ctorStats.find? (fun (n, _, _, _) => n == ctorName) with
      | some (_, _, _, s) => bundle.scoreBadness s
      | none => 0.0
    -- A rule whose every call to the relation goes to a total program (`stepConsumesSize`) consumes no
    -- size, so it is weighed and drawn as a base rule.
    let mut sizeFreeRecs : Array Name := #[]
    for (ctorName, (steps, _)) in indSched.recSchedules do
      unless ← (rewriteSchedule steps).anyM
          (MExp.stepConsumesSize key.inductiveName · (key.deriveSort == .Generator)) do
        sizeFreeRecs := sizeFreeRecs.push ctorName
    let baseScheds := indSched.baseSchedules ++
      indSched.recSchedules.filter (sizeFreeRecs.contains ·.1)
    let recScheds := indSched.recSchedules.filter (!sizeFreeRecs.contains ·.1)
    let numBaseMutual := baseScheds.filter (fun (_, (steps, _)) =>
      scheduleUsesMutualCall (rewriteSchedule steps))
    let numBase := baseScheds.length - numBaseMutual.length
    let numRec := recScheds.length + numBaseMutual.length
    let numBaseLit := Syntax.mkNumLit (toString numBase)
    let numRecLit := Syntax.mkNumLit (toString numRec)
    for (ctorName, schedule) in baseScheds do
      let (steps, sort) := schedule
      let rewrittenSteps := rewriteSchedule steps
      let isRec := scheduleUsesMutualCall rewrittenSteps
      let term ← compileWeightedProducer (rewrittenSteps, sort) outputType key.deriveSort
        freshFuelPrimeName freshSizePrimeName key.inductiveName
        weightFnIdent modifierIdent ctorName key.outputIndices (lookupCtorBadness ctorName) isRec freshSize' numBaseLit numRecLit
      let term ← guardIf key.deriveSort rewrittenSteps term
      if isRec then
        recursiveProducers := recursiveProducers.push term
        if let some t ← truncationBranch key.deriveSort rewrittenSteps outputType freshFuelPrimeName
            key.inductiveName then
          truncationProducers := truncationProducers.push t
      else
        nonRecursiveProducers := nonRecursiveProducers.push term
        -- Only a generator's weights see the size.
        if key.deriveSort != .Generator then
          nonRecursiveInductive := nonRecursiveInductive.push term
          continue
        let termInd ← compileWeightedProducer (rewrittenSteps, sort) outputType key.deriveSort
          freshFuelPrimeName freshSizePrimeName key.inductiveName
          weightFnIdent modifierIdent ctorName key.outputIndices (lookupCtorBadness ctorName) false freshSize'
          numBaseLit numRecLit (inInductivePool := true)
        nonRecursiveInductive := nonRecursiveInductive.push (← guardIf key.deriveSort rewrittenSteps termInd)
    for (ctorName, schedule) in recScheds do
      let (steps, sort) := schedule
      let term ← compileWeightedProducer (rewriteSchedule steps, sort) outputType key.deriveSort
        freshFuelPrimeName freshSizePrimeName key.inductiveName
        weightFnIdent modifierIdent ctorName key.outputIndices (lookupCtorBadness ctorName) true freshSize' numBaseLit numRecLit
      recursiveProducers := recursiveProducers.push (← guardIf key.deriveSort (rewriteSchedule steps) term)
      if let some t ← truncationBranch key.deriveSort (rewriteSchedule steps) outputType freshFuelPrimeName
          key.inductiveName then
        truncationProducers := truncationProducers.push t
    -- For checkers/enumerators with recursive constructors, add a failsafe to the base case:
    -- if no base constructor matches, return "unknown" (error) rather than "false",
    -- since a recursive constructor might succeed at a larger size.
    -- Uses `outOfFuelError` (not `genericFailure`) so that `isInconclusiveError`
    -- recognizes it as inconclusive; otherwise the failsafe reads as a definitive
    -- "false" and the checker reports false negatives from partial enumeration.
    let baseProducersWithFailsafe ← do
      if !recursiveProducers.isEmpty then
        match key.deriveSort with
        | .Checker | .Theorem =>
          let failsafe ← `((fun (_ : Unit) => $failFn $(mkIdent ``Gen.outOfFuelError)))
          pure (nonRecursiveProducers.push failsafe)
        | .Enumerator =>
          -- Under Basalt the truncation branches say what this failsafe says, per constructor.
          if Lean.Option.get (← getOptions) specimen.emitBasalt then
            pure (nonRecursiveProducers ++ (← truncationPool key.deriveSort truncationProducers))
          else
            let failsafe ← `($failFn $(mkIdent ``Gen.outOfFuelError))
            pure (nonRecursiveProducers.push failsafe)
        | .Generator => pure (nonRecursiveProducers ++ (← truncationPool key.deriveSort truncationProducers))
      else
        pure nonRecursiveProducers
    let baseProducers ← producerListTerm key.deriveSort baseProducersWithFailsafe
    let allProducers := nonRecursiveInductive ++ recursiveProducers
    let inductiveProducers ← producerListTerm key.deriveSort allProducers
    -- `specimen.matchTrees`: the same rules, in the flat lists' order, compiled as match tries.
    let poolRules : Array PoolRule := Id.run do
      let mut nonRec := #[]
      let mut recs := #[]
      for (ctorName, (steps, sort)) in baseScheds do
        let st := rewriteSchedule steps
        if scheduleUsesMutualCall st then recs := recs.push { ctor := ctorName, steps := st, sort, isRec := true }
        else nonRec := nonRec.push { ctor := ctorName, steps := st, sort, isRec := false }
      for (ctorName, (steps, sort)) in recScheds do
        recs := recs.push { ctor := ctorName, steps := rewriteSchedule steps, sort, isRec := true }
      return nonRec ++ recs
    let failsafe? ← do
      if recursiveProducers.isEmpty then pure none else
      match key.deriveSort with
      | .Checker | .Theorem => pure (some (← `((fun (_ : Unit) => $failFn $(mkIdent ``Gen.outOfFuelError)))))
      | .Enumerator =>
        if Lean.Option.get (← getOptions) specimen.emitBasalt then pure none
        else pure (some (← `($failFn $(mkIdent ``Gen.outOfFuelError))))
      | .Generator => pure none
    let fundepOn := key.deriveSort == .Generator && specimen.fundep.get (← getOptions) &&
      specimen.fundepShare.get (← getOptions) && Lean.Option.get (← getOptions) specimen.emitBasalt
    let bodies? ← trieBodies poolRules key.deriveSort key.inductiveName key.outputIndices
      ((List.range (indSched.argNames.length)).map fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}"))
      (fun r => compileWeightedProducer (r.steps, r.sort) outputType key.deriveSort
        freshFuelPrimeName freshSizePrimeName key.inductiveName
        weightFnIdent modifierIdent r.ctor key.outputIndices (lookupCtorBadness r.ctor) r.isRec freshSize'
        numBaseLit numRecLit)
      (fun r => truncationBranch key.deriveSort r.steps outputType freshFuelPrimeName key.inductiveName)
      failsafe?
      (armCompiler := if fundepOn then some fun r n => do
          let sink ← IO.mkRef #[]
          let t ← compileWeightedProducer (r.steps, r.sort) outputType key.deriveSort
            freshFuelPrimeName freshSizePrimeName key.inductiveName
            weightFnIdent modifierIdent r.ctor key.outputIndices (lookupCtorBadness r.ctor) r.isRec freshSize'
            numBaseLit numRecLit (inInductivePool := true) (numRecCallsOverride := some n) (weightSink := some sink)
          let some w := (← sink.get)[0]? | throwError "fundep: no weight for {r.ctor}"
          return (w, t)
        else none)
      (stepCompiler := if fundepOn then some fun steps => do
          let (t, _) ← StateT.run (s := #[]) (do
            let m ← steps.foldrM (fun st acc => MExp.scheduleStepToMExp st (.MId `initSize) acc outputType
              freshFuelPrimeName (.MId freshSizePrimeName) key.inductiveName
              (gen := key.deriveSort == .Generator)) (.MId fundepK)
            MExp.mexpToTSyntax m key.deriveSort)
          return t
        else none)
    let argNames := (List.range allFVars.size).map (fun i => indSched.argNames.getD i (Name.mkSimple s!"arg_{i}"))
    let freshArgIdents : TSyntaxArray `term := argNames.toArray.map (fun n => Lean.mkIdent n)
    let freshenedOutputNames := outputIndicesNonSort.filterMap (fun i => argNames[i]?)
    -- Compute paramInfo using the live fvars (handles dependent types correctly)
    let liveTypes ← getCorrectTypes allFVars key.inductiveName indLevels
    let liveTypesSyntax ← liveTypes.mapM (fun ty => PrettyPrinter.delab ty)
    let mut paramInfo : Array (Name × Expr × TSyntax `term) := #[]
    for i in [:liveTypes.size] do
      paramInfo := paramInfo.push (argNames.getD i `x, liveTypes[i]!, liveTypesSyntax[i]!)
    mkConstrainedProducerMutualPieces
      baseProducers inductiveProducers
      key.inductiveName indLevels freshArgIdents freshenedOutputNames
      outputTypes producerSort (← getLCtx) globalName key.deriveSort (some paramInfo) requiredConstraints
      (bodies?.map (·.1)) (bodies?.map (·.2))

/-- Whether Lean can already synthesise the producer/checker instance for `key`, so the pipeline can
    skip deriving it.

    Extracted from `deriveBestInductiveSchedule`, which is its original and still its main caller, so
    that the *interpreter* can ask the same question. `InterpEnv` registers leaves by hand
    (`withArbitrary`, `addChecker`, `addProducer`), and nothing checked those against what the compiled
    environment can actually synthesise. The two drifted, in both directions, with consequences that took
    a long time to read back to their cause:

  * `cedarLeaves` had no `ValidDatetime`/`ValidDuration` producer while `TypeOfLean.lean` has had
    hand-written `ArbitrarySizedSuchThat` instances for both all along — so datetime and duration
    expressions were unreachable in the interpreter only, silently biasing every Cedar measurement
    against four extension-function families.
  * `BSTInterpTest`'s `leaves` registers a checker for `Between`, which has no `DecOpt Between`
    counterpart. The interpreter therefore satisfies `Between[1,2]` from a leaf and brings up **3**
    modes; the compiled path must build `Between` from its definition, brings up **12**, and fails three
    `LE.le` modes with "not inductive and has no Decidable instance". The failure then surfaced far
    downstream as `failed to synthesize ArbitrarySizedSuchThat Nat (fun m => a_3 ≤ m)`, which names
    neither `Between` nor the leaf that caused it.

    So: one predicate, asked by both sides. -/
def instanceExistsFor (key : SpecKey) (plausible : Bool := false) : TermElabM Bool := do
  let indInfo ← getConstInfoInduct key.inductiveName
  let indTypeComponents ← getComponentsOfArrowType indInfo.type
  let argTypes := indTypeComponents.pop
  let nonSortOutputIndices := key.outputIndices.filter (fun i =>
    match argTypes[i]? with | some ty => !ty.isSort | none => true)
  -- Under `specimen.emitBasalt` a derived generator (enumerator) calls its sub-producers through
  -- `BacktrackGenFor` (`EnumFor`), binds its type parameters with Basalt's classes, and the tuple of
  -- outputs lives in `Type`: the check assumes the same. `plausible` asks for the Plausible class
  -- regardless, which is how emission finds a hand-written instance it bypassed.
  let basalt := !plausible && (key.deriveSort == .Generator || key.deriveSort == .Enumerator)
    && Lean.Option.get (← getOptions) specimen.emitBasalt && (← getEnv).contains `BacktrackGenFor
  Meta.withNewMCtxDepth do
    try
      if nonSortOutputIndices.isEmpty && key.outputIndices.length > 0 then pure true
      else if key.deriveSort == .Checker then
        -- For checkers: synthesize DecOpt (@ind args*) with all args as metavars
        let indLevelsForCheck ← indInfo.levelParams.mapM (fun _ => do
          let lv ← Meta.mkFreshLevelMVar
          pure (.succ lv))
        let numArgs := argTypes.size
        let rec buildAndCheckChecker (idx : Nat) (t : Expr) (fvars : Array Expr) (instIdx : Nat) : TermElabM Bool :=
          if idx >= numArgs then do
            let body := mkAppN (.const key.inductiveName indLevelsForCheck) fvars
            let ty ← mkAppM ``DecOpt #[body]
            let result ← Meta.synthInstance? ty
            pure result.isSome
          else do
            let argTy := (← inferType t).bindingDomain!
            let name := Name.mkSimple s!"arg_{idx}"
            let bi := if argTy.isSort then BinderInfo.implicit else .default
            withLocalDecl name bi argTy fun fv => do
              if argTy.isSort then
                let enumTy ← mkAppM ``Enum #[fv]
                let decEqTy ← mkAppM ``DecidableEq #[fv]
                withLocalDecl (Name.mkSimple s!"inst_enum_{instIdx}") .instImplicit enumTy fun _ =>
                withLocalDecl (Name.mkSimple s!"inst_deceq_{instIdx}") .instImplicit decEqTy fun _ =>
                  buildAndCheckChecker (idx + 1) (.app t fv) (fvars.push fv) (instIdx + 1)
              else
                buildAndCheckChecker (idx + 1) (.app t fv) (fvars.push fv) instIdx
        buildAndCheckChecker 0 (.const key.inductiveName indLevelsForCheck) #[] 0
      else if nonSortOutputIndices.isEmpty then pure false
      else
        -- Build properly-typed fvars by applying the inductive one arg at a time
        -- Then nest withLocalDecl for each + instImplicit for Sort-typed params
        -- Use Level.succ (fresh mvar) for each universe param — ensures Type level (not Prop)
        let indLevelsForCheck ← indInfo.levelParams.mapM (fun _ => do
          let lv ← Meta.mkFreshLevelMVar
          pure (.succ lv))
        let numArgs := argTypes.size
        let rec buildAndCheck (idx : Nat) (t : Expr) (fvars : Array Expr) (instIdx : Nat) : TermElabM Bool :=
          if idx >= numArgs then do
            -- All fvars created — now build predicate and try synthesis
            let outputFVars := nonSortOutputIndices.filterMap (fun i => fvars[i]?)
            let outputTypes ← outputFVars.mapM (fun e => inferType e)
            -- The tuple's universes are inferred from its components: the fresh level metavariables used
            -- otherwise belong to an outer depth, cannot be assigned here, and the application would
            -- fail as if no instance existed (`BacktrackGenFor` takes `α : Type`, and so does a
            -- hand-written `EnumSizedSuchThat` over a tuple of outputs).
            let outType ← tupleOfListM (throwError "empty")
              (fun t' rest => mkAppM ``Prod #[t', rest]) outputTypes
            withLocalDecl `x .default outType fun xFvar => do
              let mut projections : Array Expr := #[]
              let mut currentExpr := xFvar
              for i in [:outputFVars.length] do
                if outputFVars.length == 1 then projections := projections.push currentExpr
                else if i < outputFVars.length - 1 then
                  projections := projections.push (.proj ``Prod 0 currentExpr)
                  currentExpr := .proj ``Prod 1 currentExpr
                else projections := projections.push currentExpr
              let mut appArgs : Array Expr := #[]
              let mut outIdx := 0
              for i in [:fvars.size] do
                if i ∈ nonSortOutputIndices then
                  appArgs := appArgs.push projections[outIdx]!
                  outIdx := outIdx + 1
                else
                  appArgs := appArgs.push fvars[i]!
              let body := mkAppN (.const key.inductiveName indLevelsForCheck) appArgs
              let pred ← mkLambdaFVars #[xFvar] body
              -- Under `specimen.emitBasalt` a derived generator calls its sub-producers through
              -- `BacktrackGenFor`, and an enumerator through `EnumFor`, so that is the instance that has to
              -- exist; a Plausible-path instance alone does not satisfy the call, and the dependency is
              -- derived. `plausible` asks for the Plausible class
              -- regardless, which is how emission finds a hand-written instance it bypassed.
              let tcName ← match key.deriveSort with
                | .Generator => pure (if basalt then `BacktrackGenFor else ``ArbitrarySizedSuchThat)
                | .Enumerator => pure (if basalt then `EnumFor else ``EnumSizedSuchThat)
                | .Checker | .Theorem => throwError "synthInstance check: checker case should be handled above"
              let ty ← mkAppM tcName #[outType, pred]
              let result ← Meta.synthInstance? ty
              pure result.isSome
          else do
            -- Get the type of the next arg from the partially-applied inductive
            let argTy := (← inferType t).bindingDomain!
            let name := Name.mkSimple s!"arg_{idx}"
            let bi := if argTy.isSort then BinderInfo.implicit else .default
            -- Under Basalt the check assumes what the emitted producer binds a type parameter with:
            -- a `Type` (`BacktrackGenFor` takes `α : Type`) carrying Basalt's instances, rather than a
            -- `Sort` carrying Plausible's.
            if basalt && argTy.isSort then
              discard <| Meta.isDefEq argTy (mkSort Level.one)
            let argTy ← instantiateMVars argTy
            withLocalDecl name bi argTy fun fv => do
              -- If Sort-typed, add Arbitrary + DecidableEq instance fvars
              if argTy.isSort then
                -- Under Basalt, `Basalt.ArbitrarySized`, which is what the emitted producer binds a type
                -- parameter with (`basaltUnconstrainedClass`). `Basalt.Arbitrary` is stronger: it yields
                -- `ArbitrarySized`, not the other way round, so assuming it would pass a hand-written
                -- producer that needs it, which the emitted call then fails to find.
                let arbTy ← mkAppM (if basalt then Name.mkStr2 "Basalt" "ArbitrarySized"
                  else ``Plausible.Arbitrary) #[fv]
                let decEqTy ← mkAppM ``DecidableEq #[fv]
                withLocalDecl (Name.mkSimple s!"inst_arb_{instIdx}") .instImplicit arbTy fun _ =>
                withLocalDecl (Name.mkSimple s!"inst_deceq_{instIdx}") .instImplicit decEqTy fun _ =>
                  buildAndCheck (idx + 1) (.app t fv) (fvars.push fv) (instIdx + 1)
              else
                buildAndCheck (idx + 1) (.app t fv) (fvars.push fv) instIdx
        buildAndCheck 0 (.const key.inductiveName indLevelsForCheck) #[] 0
    catch _ => pure false

/-- Recursively derives the best schedule for a SpecKey, populating the memo with
    all transitive dependencies. Returns the score for this spec.

    Follows QuickChick's `inductive_best_valid_schedule` pattern:
    1. Check memo (return cached if found, or optimistic score if inProgress/cycle)
    2. Check if instance already exists (return totalScore)
    3. Insert inProgress placeholder
    4. Derive schedules for each constructor
    5. Collect NonRec deps from chosen schedules → recursively derive
    6. Store result in memo -/
partial def deriveBestInductiveSchedule (key : SpecKey)
    (memo : IO.Ref (Std.HashMap SpecKey MemoEntry))
    (scheduleRewriter : List ScheduleStep → List ScheduleStep := id)
    (reuse : Option (InductiveSchedule × List Name) := none)
    (refresh : Bool := false) : TermElabM Score := do
  -- 1. Check memo
  let current ← memo.get
  let previousProps ← match current[key]? with
    | some (.inProgress _) | some (.failed _) => return default
    | some (.done indSched) =>
      if !refresh then return indSched.score
      pure indSched.props
    | none => pure []

  -- 2. Non-inductive heads (e.g. LE.le, Not) — try to find an existing instance
  unless (← isInductive key.inductiveName) do
    -- For non-inductives, check if a Decidable instance exists (gives DecOpt via [Decidable P] : DecOpt P).
    -- That only serves a check: a mode producing some arguments (`[a, a'] ← a < a'`) needs its own
    -- producer instance.
    let hasInstance ← if !key.outputIndices.isEmpty then
        try instanceExistsFor key catch _ => pure false
      else try
      Meta.withNewMCtxDepth do
        -- Build a proposition with metavar args and check Decidable
        let info ← getConstInfo key.inductiveName
        let mut t := .const key.inductiveName (info.levelParams.map fun _ => .zero)
        let arity := (← getComponentsOfArrowType info.type).size - 1
        for _ in List.range arity do
          let argTy := (← inferType t).bindingDomain!
          let mv ← Meta.mkFreshExprMVar (some argTy)
          t := .app t mv
        let result ← Meta.synthInstance? (← mkAppM ``Decidable #[t])
        pure result.isSome
      catch _ => pure false
    if hasInstance then
      let trivialSched : InductiveSchedule := { key, argNames := [], recFnName := `_, baseSchedules := [], recSchedules := [], score := default, alreadyExists := true }
      memo.modify (·.insert key (.done trivialSched))
      let bundle ← Scoring.getActiveScorerBundle
      return bundle.emptyScore
    else
      memo.modify (·.insert key (.failed s!"{key.inductiveName} is not inductive and has no {if key.outputIndices.isEmpty then "Decidable" else "producer"} instance"))
      let bundle ← Scoring.getActiveScorerBundle
      return bundle.penaltyScore

  -- Check if instance already exists — skip derivation if so
  let indInfo ← getConstInfoInduct key.inductiveName
  let indTypeComponents ← getComponentsOfArrowType indInfo.type
  let argTypes := indTypeComponents.pop
  let _ := argTypes
  let _ := indInfo
  let instanceExists ← instanceExistsFor key
  if instanceExists then
    let trivialSched : InductiveSchedule := { key, argNames := [], recFnName := `_, baseSchedules := [], recSchedules := [], score := default, alreadyExists := true }
    memo.modify (·.insert key (.done trivialSched))
    let bundle ← Scoring.getActiveScorerBundle
    return bundle.emptyScore

  -- 3. Insert inProgress placeholder (cycle detection)
  memo.modify (·.insert key (.inProgress previousProps))
  -- (what the schedules kept by `reuse` read still counts)
  if reuse.isNone then inventionReads.modify (·.erase key)
  withMemoProvenance key do
  let startTime ← IO.monoNanosNow

  -- 4. Derive schedules for each constructor
  let indInfo ← getConstInfoInduct key.inductiveName
  -- (the arity only: the arguments' types are read where they are declared, `withArrowTypeArgsDND`)
  let arity := (← getComponentsOfArrowType indInfo.type).size - 1
  let varPool := #["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"]
  let argNames := (List.range arity).map (fun i => Name.mkSimple (varPool.getD i s!"v{i}"))


  let mut baseSchedules : List (Name × Schedule) := []
  let mut recSchedules : List (Name × Schedule) := []
  let mut allDeps : Array ScheduleDep := #[]

  try
    let results ← withArrowTypeArgsDND indInfo.type argNames.toArray fun argFVars => do
      let argTypes ← argFVars.mapM (inferType ·)
      let mut localCtx ← getLCtx
      let mut freshUnknowns := #[]
      -- Reusing schedules: name the arguments as they were named, if those names are free here.
      let lctx0 := localCtx
      let prevNames? : Option (List Name) := reuse.bind fun (s, _) =>
        if s.argNames.length == argNames.length &&
            s.argNames.all (fun n => (lctx0.findFromUserName? n).isNone) &&
            (lctx0.findFromUserName? s.recFnName).isNone &&
            !s.argNames.contains s.recFnName && s.argNames.eraseDups.length == s.argNames.length
        then some s.argNames else none
      for argName in argNames, i in [:argNames.length] do
        let freshArgName := match prevNames? with
          | some ns => ns.getD i (localCtx.getUnusedName argName)
          | none => localCtx.getUnusedName argName
        localCtx := localCtx.renameUserName argName freshArgName
        freshUnknowns := freshUnknowns.push freshArgName

      let freshenedInputNames := freshUnknowns.toList.filter
        (fun n => key.outputIndices.all (fun idx => freshUnknowns.getD idx `_ != n))
      let freshenedOutputNamesTypesIndices : List (Name × Expr × Nat) :=
        key.outputIndices.map (fun idx => (freshUnknowns.getD idx `x, argTypes.getD idx (mkSort .zero), idx))
      let freshRecFnName := match reuse, prevNames? with
        | some (s, _), some _ => s.recFnName
        | _, _ => localCtx.getUnusedName `aux_arb
      -- `reuse := (s, cs)`: keep `s`'s schedules for constructors outside `cs`, if named alike.
      let kept : Option InductiveSchedule := reuse.bind fun (s, _) =>
        if s.argNames == freshUnknowns.toList && s.recFnName == freshRecFnName then some s else none
      let redo : List Name := (reuse.map (·.2)).getD []

      let mut base : List (Name × Schedule) := []
      let mut rec_ : List (Name × Schedule) := []
      let mut deps : Array ScheduleDep := #[]
      let mut ctorStats : List (Name × Nat × Nat × Score) := []
      -- Constructors without a schedule, and why. A mode missing any rule fails to derive.
      let mut dropped : Array MessageData := #[]

      for ctorName in indInfo.ctors do
        if let some s := kept then
          unless redo.contains ctorName do
            let keptSched? := (s.baseSchedules.lookup ctorName).map (false, ·) <|>
              (s.recSchedules.lookup ctorName).map (true, ·)
            if let (some (isRecK, schedule), some st) := (keptSched?, s.ctorStats.find? (·.1 == ctorName)) then
              ctorStats := ctorStats ++ [st]
              for dep in collectNonRecDeps schedule.1 do
                if !deps.contains dep then deps := deps.push dep
              if isRecK then rec_ := rec_ ++ [(ctorName, schedule)] else base := base ++ [(ctorName, schedule)]
              continue
        try
          let ctorStart ← IO.monoNanosNow
          let currentMemo ← memo.get
          let termElabCtx ← readThe Lean.Elab.Term.Context
          let deriveDep : SpecKey → MetaM Unit := fun depKey => do
            let _ ← (deriveBestInductiveSchedule depKey memo scheduleRewriter).run termElabCtx
          let resultOption ← (UnifyM.runInMetaM
            (getProducerScheduleForInductiveConstructor key.inductiveName ctorName
              freshenedOutputNamesTypesIndices freshenedInputNames freshUnknowns
              key.deriveSort localCtx freshRecFnName currentMemo (some memo) deriveDep)
              emptyUnifyState)
          let ctorEnd ← IO.monoNanosNow
          let ctorElapsed := (ctorEnd - ctorStart) / 1000
          match resultOption with
          | some result =>
            let (scheduleSteps, scheduleSort) := result.schedule
            ctorStats := ctorStats ++ [(ctorName, ctorElapsed, result.schedulesConsidered, result.score)]
            let rewrittenSteps := scheduleRewriter scheduleSteps
            let schedule := (rewrittenSteps, scheduleSort)
            let ctorDeps := collectNonRecDeps rewrittenSteps
            for dep in ctorDeps do
              if !deps.contains dep then
                deps := deps.push dep
            let isRec ← isConstructorRecursive key.inductiveName ctorName
            if isRec || scheduleUsesMutualCall rewrittenSteps then
              rec_ := rec_ ++ [(ctorName, schedule)]
            else
              base := base ++ [(ctorName, schedule)]
          | none =>
            trace[specimen.droppedCtors] m!"dropped {ctorName} from {key.inductiveName}\
              {key.outputIndices} as {repr key.deriveSort}: no schedule found"
            dropped := dropped.push m!"{ctorName}: no schedule found"
        catch e =>
          trace[specimen.droppedCtors] m!"dropped {ctorName} from {key.inductiveName}\
            {key.outputIndices} as {repr key.deriveSort}: {e.toMessageData}"
          dropped := dropped.push m!"{ctorName}: {e.toMessageData}"
      unless dropped.isEmpty do
        throwError m!"{key.inductiveName}{key.outputIndices} has no schedule for \
          {MessageData.joinSep dropped.toList "; "}"
      return (base, rec_, deps, freshUnknowns.toList, freshRecFnName, ctorStats)

    let (base, rec_, deps, fNames, (rFnName, ctorStats)) := results
    baseSchedules := base
    recSchedules := rec_
    allDeps := deps
    -- 5. Recursively derive deps
    for dep in deps do
      if dep.kind == .relation || dep.kind == .checker then
        let depKey : SpecKey := { inductiveName := dep.inductiveName, outputIndices := dep.outputIndices, deriveSort := dep.deriveSort }
        let _ ← deriveBestInductiveSchedule depKey memo scheduleRewriter
    -- 6. Store result
    let endTime ← IO.monoNanosNow
    let elapsed := (endTime - startTime) / 1000
    let ctorScoreList := ctorStats.map fun (name, _, _, s) => (name, s)
    let score ← PatternCoverage.computeInductiveScore key.inductiveName key.outputIndices ctorScoreList
    let indSched : InductiveSchedule := {
      key := key
      argNames := fNames
      recFnName := rFnName
      baseSchedules := base
      recSchedules := rec_
      score := score
      derivationTimeUs := elapsed
      ctorStats := ctorStats
      props := previousProps
      inventedOutputIdxs := schedulesInventedOutputIdxs (← memo.get) key (base ++ rec_)
    }
    memo.modify (·.insert key (.done indSched))
    -- Provisional in a cycle, where a mode used may not be done; `settleModes` corrects it.
    unless refresh do
      let m ← memo.get
      let value ← Specimen.inventsOutput.ofEntry
        (fun k => pure ⟨Specimen.storedInvention m[k]?⟩) key (some (.done indSched))
      if value.invents then Specimen.inventsOutput.store memo key value
    -- Store its finiteness for the scorer (`specimen.emitTotal`).
    if Lean.Option.get (← getOptions) specimen.emitTotal &&
        (key.deriveSort == .Checker || key.deriveSort == .Enumerator) then
      let m ← memo.get
      let v ← Specimen.finiteness.ofEntry (Specimen.finiteness.read m) key (some (.done indSched))
      Specimen.finiteness.store memo key v
    return score
  catch e =>
    let msg ← e.toMessageData.toString
    memo.modify (·.insert key (.failed s!"Failed to derive schedules for {key.inductiveName}: {msg}"))
    let bundle ← Scoring.getActiveScorerBundle
    return bundle.penaltyScore

/-- Derives schedules for a spec and returns the dependencies (Source.NonRec calls)
    without compiling to code. Used by auto-derive to discover what instances are needed. -/
def collectSpecDependencies
  (_args : Array Expr) (outputVars : Array Expr) (outputTypes : Array Expr)
  (constrainingInductive : Name) (_inductiveLevels : List Level)
  (constrArgs : Array Expr) (deriveSort : DeriveSort)
  (scheduleRewriter : List ScheduleStep → List ScheduleStep := id)
  (recFnNameOverride : Option Name := none) :
  TermElabM (Array ScheduleDep) := do
  let inductiveName := constrainingInductive
  let outputFVars := outputVars.map Expr.fvarId!
  let mut outputIdxs : Array Nat := #[]
  for i in [:constrArgs.size] do
    let arg := constrArgs[i]!
    if arg.isFVar && outputFVars.contains arg.fvarId! then
      outputIdxs := outputIdxs.push i
  if outputIdxs.isEmpty then
    throwError m!"cannot find output indices"
  let inductiveVal ← getConstInfoInduct inductiveName
  let argNames ← constrArgs.mapIdxM
    (fun i (ident : Expr) =>
      if ident.isFVar then ident.fvarId!.getUserName
      else if let some outIdx := outputIdxs.findIdx? (· == i) then
        outputVars[outIdx]!.fvarId!.getUserName
      else throwError m!"{ident} is expected to be a variable.")
  withArrowTypeArgsDND inductiveVal.type argNames (fun _ => do
    let mut localCtx ← getLCtx
    let mut freshUnknowns := #[]
    for argName in argNames do
      let freshArgName := localCtx.getUnusedName argName
      localCtx := localCtx.renameUserName argName freshArgName
      freshUnknowns := freshUnknowns.push freshArgName
    let freshenedOutputNames := outputIdxs.map (fun idx => freshUnknowns[idx]!)
    let freshenedInputNamesExcludingOutput := freshUnknowns.toList.filter
      (fun n => freshenedOutputNames.toList.all (· != n))
    let outputNamesTypesIndices : List (Name × Expr × Nat) :=
      (List.range outputIdxs.size).map (fun i =>
        (freshenedOutputNames[i]!, outputTypes[i]!, outputIdxs[i]!))
    let freshRecFnName := recFnNameOverride.getD (localCtx.getUnusedName `aux_arb)
    let mut allDeps : Array ScheduleDep := #[]
    for ctorName in inductiveVal.ctors do
      let resultOption ← (UnifyM.runInMetaM
        (getProducerScheduleForInductiveConstructor inductiveName ctorName outputNamesTypesIndices
          freshenedInputNamesExcludingOutput freshUnknowns deriveSort localCtx freshRecFnName)
          emptyUnifyState)
      match resultOption with
      | some result =>
        let (scheduleSteps, _) := result.schedule
        let rewrittenSteps := scheduleRewriter scheduleSteps
        let deps := collectNonRecDeps rewrittenSteps
        for dep in deps do
          if !allDeps.contains dep then
            allDeps := allDeps.push dep
      | none => pure ()
    return allDeps)

/-- Like `deriveConstrainedProducer` but returns the components needed for assembly
    into either a standalone instance or a mutual def block.
    Returns: (baseProducers, inductiveProducers, freshenedOutputNames, freshArgIdents, outputTypes, localCtx, inductiveName, inductiveLevels, producerSort) -/
def deriveConstrainedProducerParts
  (_args : Array Expr) (outputVars : Array Expr) (outputTypes : Array Expr)
  (constrainingInductive : Name) (inductiveLevels : List Level)
  (constrArgs : Array Expr) (deriveSort : DeriveSort)
  (scheduleRewriter : List ScheduleStep → List ScheduleStep := id)
  (recFnNameOverride : Option Name := none) :
  TermElabM (TSyntax `term × TSyntax `term × Array Name × TSyntaxArray `term × Array Expr × LocalContext × Name × List Level × ProducerSort) := do
  let producerSort := convertDeriveSortToProducerSort deriveSort
  -- Identify which argument positions are outputs (to be generated)
  let inductiveName := constrainingInductive
  let outputFVars := outputVars.map Expr.fvarId!
  let mut outputIdxs : Array Nat := #[]
  for i in [:constrArgs.size] do
    let arg := constrArgs[i]!
    if arg.isFVar && outputFVars.contains arg.fvarId! then
      outputIdxs := outputIdxs.push i
  if outputIdxs.isEmpty then
    throwError m!"cannot find output indices, try specifying the implicit arguments"
  -- Extract argument names from the user's application of the inductive
  let inductiveVal ← getConstInfoInduct inductiveName
  let argNames ← constrArgs.mapIdxM
    (fun i (ident : Expr) =>
      if ident.isFVar then ident.fvarId!.getUserName
      else if let some outIdx := outputIdxs.findIdx? (· == i) then
        outputVars[outIdx]!.fvarId!.getUserName
      else throwError m!"{ident} is expected to be a variable.")
  -- Build the output product type (e.g., α × β for two outputs)
  let _outputType ← tupleOfListM (throwError "no output types")
    (fun t rest => do
      let u ← Meta.mkFreshLevelMVar
      let v ← Meta.mkFreshLevelMVar
      pure (Lean.mkApp2 (Lean.mkConst ``Prod [u, v]) t rest)) outputTypes.toList
  let (baseProducers, inductiveProducers, freshenedOutputNames, freshArgIdents, localCtx) ←
  -- Freshen argument names to avoid capture, then derive schedules per constructor
    withArrowTypeArgsDND inductiveVal.type argNames (fun _ => do
      let mut localCtx ← getLCtx
      let mut freshUnknowns := #[]
      for argName in argNames do
        let freshArgName := localCtx.getUnusedName argName
        localCtx := localCtx.renameUserName argName freshArgName
        freshUnknowns := freshUnknowns.push freshArgName
      let freshenedOutputNames := outputIdxs.map (fun idx => freshUnknowns[idx]!)
      let freshenedInputNamesExcludingOutput := freshUnknowns.toList.filter
        (fun n => freshenedOutputNames.toList.all (· != n))
      let outputNamesTypesIndices : List (Name × Expr × Nat) :=
        (List.range outputIdxs.size).map (fun i =>
          (freshenedOutputNames[i]!, outputTypes[i]!, outputIdxs[i]!))
      let mut nonRecursiveProducers := #[]
      let mut recursiveProducers := #[]
      let mut truncationProducers := #[]
      let freshFuelPrimeName := localCtx.getUnusedName `fuel'
      let freshSizePrimeName := localCtx.getUnusedName `size'
      let freshSize' := mkIdent freshSizePrimeName
      let freshRecFnName := recFnNameOverride.getD (localCtx.getUnusedName (match deriveSort with
        | .Generator => `aux_arb | .Enumerator => `aux_enum | _ => `aux_dec))
      -- Resolve the active weight function and optional modifier for constructor frequency
      let weightEntry ← Scoring.getActiveWeightFn
      let weightFnIdent := mkIdent weightEntry.leanName
      let modifierEntry ← Scoring.getActiveWeightModifier
      let modifierIdent : Option Ident := modifierEntry.map (fun e => mkIdent e.leanName)
      let outputIndicesLit := Lean.quote outputIdxs.toList
      let deriveSortLit ← match deriveSort with
        | .Generator => `(Schedules.DeriveSort.Generator)
        | .Enumerator => `(Schedules.DeriveSort.Enumerator)
        | .Checker => `(Schedules.DeriveSort.Checker)
        | .Theorem => `(Schedules.DeriveSort.Theorem)
      -- Pre-count base vs recursive constructors for the weight function
      let mut numBaseCtors := 0
      let mut numRecCtors := 0
      for ctorName in inductiveVal.ctors do
        let isRec ← (isConstructorRecursive inductiveName ctorName)
        if isRec then numRecCtors := numRecCtors + 1
        else numBaseCtors := numBaseCtors + 1
      let numBaseLit := Syntax.mkNumLit (toString numBaseCtors)
      let numRecLit := Syntax.mkNumLit (toString numRecCtors)
      -- For each constructor: derive a schedule, compile to syntax
      for ctorName in inductiveVal.ctors do
        let resultOption ← (UnifyM.runInMetaM
          (getProducerScheduleForInductiveConstructor inductiveName ctorName outputNamesTypesIndices
            freshenedInputNamesExcludingOutput freshUnknowns deriveSort localCtx freshRecFnName)
            emptyUnifyState)
        match resultOption with
        | some result =>
          let (scheduleSteps, scheduleSort) := result.schedule
          let rewrittenSteps := scheduleRewriter scheduleSteps
          let schedule := (rewrittenSteps, scheduleSort)
          let (subProducer, requiredInsts) ← StateT.run (s := #[]) (do
            let mexp ← MExp.scheduleToMExp schedule (.MId `size) (.MId `initSize) _outputType (fuelPrimeName := freshFuelPrimeName) (sizePrimeName := freshSizePrimeName) (targetInductive := inductiveName)
            MExp.mexpToTSyntax mexp deriveSort)
          if !requiredInsts.isEmpty then
            let outputIdxsStr := outputNamesTypesIndices.map (fun (n, _, i) => s!"{n}@{i}")
            trace[plausible.deriving.arbitrary] m!"[{repr deriveSort}] {inductiveName} (outputs: {outputIdxsStr}) constructor {ctorName} requires: {requiredInsts}"
          let isRecursive ← (isConstructorRecursive inductiveName ctorName) <||> pure (scheduleUsesMutualCall rewrittenSteps)
          let ctorNameLit := Lean.quote ctorName
          -- Number of size-consuming calls, counted on the *rewritten* steps as `compileWeightedProducer`
          -- does: the mutual rewrite is what turns sibling calls into the recursive calls being counted.
          let numRecCallsLit :=
            Syntax.mkNumLit (toString (Schedules.countSizeConsumingCalls inductiveName rewrittenSteps))
          if isRecursive then
            let subProducerTerm ← match producerSort with
              | .Generator =>
                let args : Array (TSyntax `term) :=
                  #[ctorNameLit, outputIndicesLit, deriveSortLit, (← `(0)), (← `(true)), freshSize',
                     numBaseLit, numRecLit, numRecCallsLit]
                let finalWeight ← foldedWeight weightFnIdent modifierIdent args freshSizePrimeName
                weightedBranch finalWeight subProducer
              | .Enumerator => enumeratorBranch subProducer
            recursiveProducers := recursiveProducers.push (← guardIf deriveSort rewrittenSteps subProducerTerm)
            if let some t ← truncationBranch deriveSort rewrittenSteps _outputType freshFuelPrimeName
                inductiveName then
              truncationProducers := truncationProducers.push t
          else
            let subGeneratorTerm ← match producerSort with
              | .Generator =>
                let args : Array (TSyntax `term) :=
                  #[ctorNameLit, outputIndicesLit, deriveSortLit, (← `(0)), (← `(false)), (← `(0)),
                     numBaseLit, numRecLit, numRecCallsLit]
                let finalWeight ← foldedWeight weightFnIdent modifierIdent args freshSizePrimeName
                weightedBranch finalWeight subProducer
              | .Enumerator => enumeratorBranch subProducer
            nonRecursiveProducers := nonRecursiveProducers.push (← guardIf deriveSort rewrittenSteps subGeneratorTerm)
        | none => throwError m!"Unable to derive producer schedule for constructor {ctorName}"
      if nonRecursiveProducers.isEmpty && recursiveProducers.isEmpty then
        throwError "Cannot derive constrained producer for '{inductiveName}': no constructor schedules were generated"
      if nonRecursiveProducers.isEmpty then
        throwError "Cannot derive constrained producer for '{inductiveName}': all constructors are recursive (no finite base case)"
      let baseProducers ← producerListTerm deriveSort (nonRecursiveProducers ++ (← truncationPool deriveSort truncationProducers))
      let inductiveProducers ← producerListTerm deriveSort (nonRecursiveProducers ++ recursiveProducers)
      return (baseProducers, inductiveProducers, freshenedOutputNames, Lean.mkIdent <$> freshUnknowns, localCtx))
  return (baseProducers, inductiveProducers, freshenedOutputNames, freshArgIdents, outputTypes, localCtx, inductiveName, inductiveLevels, producerSort)


private def deriveArbitrarySuchThatInstance'
  (args : Array Expr)
  (outVars : Array Expr)
  (outTypes : Array Expr)
  (constrainingInductive : Name)
  (inductiveLevels : List Level)
  (constrArgs : Array Expr) :
  TermElabM (TSyntax `command) := do
  deriveConstrainedProducer args outVars outTypes constrainingInductive inductiveLevels constrArgs (deriveSort := .Generator)

/-- Peels nested existentials from `∃ x₁, ∃ x₂, ..., P x₁ x₂ ...`, calling `action` inside
    the nested lambdaTelescope scopes so that fvars remain in scope. -/
private partial def peelExistentialsAux (body : Expr) (outVars : Array Expr) (outTypes : Array Expr)
    (action : Expr → Array Expr → Array Expr → TermElabM α) : TermElabM α := do
  match body.app2? ``Exists with
  | .some (outTy, innerBody) =>
    let innerBody ← whnf innerBody
    lambdaTelescope innerBody fun binders innerBody' => do
      if h : binders.size > 0 then
        peelExistentialsAux innerBody' (outVars.push binders[0]) (outTypes.push outTy) action
      else
        action body outVars outTypes
  | .none => action body outVars outTypes

/-- Parses the user-supplied derivation constraint, extracting the input args, output vars, output types,
    constraining inductive name, its levels, and its arguments. Supports multiple existential outputs. -/
private def withParsedDerivingArgs (input : Expr)
  (action :
    (args : Array Expr) → (outVars : Array Expr) → (outTypes : Array Expr) →
    (constrInd : Name) → (constrLevels : List Level) → (constrArgs : Array Expr) → TermElabM α) : TermElabM α :=
  lambdaTelescope input <|
  fun args body => do
  peelExistentialsAux body #[] #[] fun innerBody outVars outTypes => do
  if outVars.isEmpty then
    throwError m!"Error in parsing constraint: {body} is not of the form ∃ x, P."
  innerBody.withApp <|
  fun ind indArgs => do
  if !ind.isConst then throwError m!"Error in parsing constraint: {ind} is expected to be a constant."
  let indName := ind.constName!
  let indLevels := ind.constLevels!
  action args outVars outTypes indName indLevels indArgs

/-- Derives an instance of the `ArbitrarySuchThat` typeclass,
    where `outputVar` and `outputTypeSyntax` are the name & type of the value to be generated,
    and `constrainingProp` is a proposition which generated values need to satisfy -/
def deriveArbitrarySuchThatInstance (tm : Term) : TermElabM Command := do
  let e ← elabTerm tm .none
  withParsedDerivingArgs e deriveArbitrarySuchThatInstance'

def deriveEnumSuchThatInstance' (args : Array Expr) (outVars : Array Expr) (outTypes : Array Expr)
  (constrainingProp : Name) (inductiveLevels : List Level) (constrArgs : Array Expr) : TermElabM (TSyntax `command) :=
  deriveConstrainedProducer args outVars outTypes constrainingProp inductiveLevels constrArgs (deriveSort := .Enumerator)

/-- Derives an instance of the `EnumSuchThat` typeclass,
    where `outputVar` and `outputTypeSyntax` are the name & type of the value to be generated,
    and `constrainingProp` is a proposition which generated values need to satisfy -/
def deriveEnumSuchThatInstance (tm : Term) : TermElabM Command := do
  let e ← elabTerm tm .none
  withParsedDerivingArgs e deriveEnumSuchThatInstance'

/-- Command for deriving a constrained generator for an inductive relation -/
syntax (name := generator_deriver) "derive_generator" term : command

/-- Elaborator for the `derive_generator` command which derives a constrained generator
    using generator schedules from Testing Theorems & the unification algorithm from Generating Good Generators -/
def elabDeriveGenerator : CommandElab := fun stx => do
  (resetDerivationCaches : IO Unit)
  match stx with
  | `(derive_generator $descr:term) => do
    -- Derive an instance of the `ArbitrarySuchThat` typeclass
    let typeClassInstance ← liftTermElabM <| deriveArbitrarySuchThatInstance descr

    -- Pretty-print the derived generator
    let genFormat ← liftCoreM (PrettyPrinter.ppCommand typeClassInstance)

    -- Display the code for the derived generator to the user
    -- & prompt the user to accept it in the VS Code side panel.
    -- Suppressed under `set_option specimen.silent true`.
    unless (← inSilentMode) do
      liftTermElabM $ Tactic.TryThis.addSuggestion stx
        (Format.pretty genFormat) (header := "Try this generator: ")

    elabCommand typeClassInstance

  | _ => throwUnsupportedSyntax

/-- Command for deriving a constrained generator with multi-output hypothesis steps -/
syntax (name := generator_multi_deriver) "derive_generator_multi" term : command

/-- Elaborator for `derive_generator_multi` — same as `derive_generator` but allows each
    hypothesis to produce maximally many outputs at once (requires multi-output instances). -/
def elabDeriveGeneratorMulti : CommandElab := fun stx => do
  (resetDerivationCaches : IO Unit)
  match stx with
  | `(derive_generator_multi $descr:term) => do
    withScope (fun scope => { scope with opts := scope.opts.set `specimen.multiOutput true }) do
      let typeClassInstance ← liftTermElabM <| deriveArbitrarySuchThatInstance descr
      let genFormat ← liftCoreM (PrettyPrinter.ppCommand typeClassInstance)
      unless (← inSilentMode) do
        liftTermElabM $ Tactic.TryThis.addSuggestion stx
          (Format.pretty genFormat) (header := "Try this generator: ")
      elabCommand typeClassInstance
  | _ => throwUnsupportedSyntax

/-- Command for deriving a constrained enumerator for an inductive relation -/
syntax (name := enumerator_deriver) "derive_enumerator" term : command

/-- Elaborator for `derive_enumerator`. The command is the single-relation command `derive_mutual` superseded, and is not ported to
    Basalt: it emits a lazy-list enumerator with `specimen.emitBasalt` set or not. -/
def elabDeriveScheduledEnumerator : CommandElab := fun stx => do
  (resetDerivationCaches : IO Unit)
  withScope (fun sc => { sc with opts := sc.opts.setBool `specimen.emitBasalt false }) do
  match stx with
  | `(derive_enumerator $descr:term) => do
    -- Derive an instance of the `Enumerate` typeclass
    let typeClassInstance ← liftTermElabM <| deriveEnumSuchThatInstance descr

    -- Pretty-print the derived generator
    let genFormat ← liftCoreM (PrettyPrinter.ppCommand typeClassInstance)

    -- Display the code for the derived enumerator to the user
    -- & prompt the user to accept it in the VS Code side panel.
    -- Suppressed under `set_option specimen.silent true`.
    unless (← inSilentMode) do
      liftTermElabM $ Tactic.TryThis.addSuggestion stx
        (Format.pretty genFormat) (header := "Try this enumerator: ")

    elabCommand typeClassInstance

  | _ => throwUnsupportedSyntax

/-! ## Mutual derivation command

`derive_mutual` derives multiple constrained producers/checkers/enumerators simultaneously,
allowing them to call each other for recursive/mutual-recursive relations.

### Syntax:
```
derive_mutual
  generator (fun τ => ∃ (Γ : List type) (e : term), typing Γ e τ),
  generator_multi (∃ (Γ : List type) (e : term) (τ : type), typing Γ e τ),
  checker (fun Γ e τ => typing Γ e τ)
```

Each entry is either `generator`, `generator_multi`, `enumerator`, or `checker` followed by
a term describing the constraint. Entries in the same SCC are compiled into a shared
`mutual` block with cross-calls rewritten to `Source.MutRec`.
-/

/-- Command for deriving multiple constrained generators in sequence,
    each with multi-output hypothesis steps enabled.
    Later entries can use instances derived by earlier ones.
    Each entry can optionally be prefixed with a sort keyword (default: generator). -/
syntax mutualEntry := ("generator" <|> "enumerator" <|> "checker")? term
syntax (name := mutual_deriver) Term.attrKind "derive_mutual" mutualEntry,+ : command

/-- Derives a constrained producer instance directly from a ScheduleDep,
    without going through syntax parsing. Returns the instance command. -/
def deriveFromScheduleDep (dep : ScheduleDep) (scheduleRewriter : List ScheduleStep → List ScheduleStep := id)
    (recFnNameOverride : Option Name := none) : TermElabM (TSyntax `command) := do
  let indInfo ← getConstInfoInduct dep.inductiveName
  let indLevels := indInfo.levelParams.map (Level.param ·)
  -- (the arity only: the arguments' types are read where they are declared, `withArrowTypeArgsDND`)
  let arity := (← getComponentsOfArrowType indInfo.type).size - 1
  -- Create fvars for all args
  let argNames : Array Name := Id.run do
    let mut result := #[]
    let mut inpIdx := 0
    let mut outIdx := 0
    for i in [:arity] do
      if i ∈ dep.outputIndices then
        result := result.push (Name.mkSimple s!"out_{outIdx}")
        outIdx := outIdx + 1
      else
        result := result.push (Name.mkSimple s!"inp_{inpIdx}")
        inpIdx := inpIdx + 1
    result
  withArrowTypeArgsDND indInfo.type argNames fun allFVars => do
    let argTypes ← allFVars.mapM (inferType ·)
    let inputFVars := Id.run do
      let mut result := #[]
      for i in [:argTypes.size] do
        if i ∉ dep.outputIndices then
          result := result.push allFVars[i]!
      result
    let outputFVars := Id.run do
      let mut result := #[]
      for i in [:argTypes.size] do
        if i ∈ dep.outputIndices then
          result := result.push allFVars[i]!
      result
    let outputTypes := dep.outputIndices.filterMap (fun i => argTypes[i]?)
    let deriveSort := dep.deriveSort
    let parts ← deriveConstrainedProducerParts inputFVars outputFVars outputTypes.toArray
      dep.inductiveName indLevels allFVars deriveSort scheduleRewriter recFnNameOverride
    let (baseProducers, inductiveProducers, freshenedOutputNames, freshArgIdents, outTypes, localCtx, _, _, producerSort) := parts
    mkConstrainedProducerTypeClassInstance baseProducers inductiveProducers
      dep.inductiveName indLevels freshArgIdents freshenedOutputNames.toList
      outTypes.toList producerSort localCtx

/-- A generated `def` or `instance` command marked `noncomputable`, in its modifiers. -/
def markNoncomputable (cmd : TSyntax `command) : TSyntax `command :=
  let raw := cmd.raw
  if raw.getKind != ``Lean.Parser.Command.declaration then cmd else
  let mods := raw[0]
  let mods := mods.setArg 4 (mkNullNode #[mkNode ``Lean.Parser.Command.noncomputable #[mkAtom "noncomputable"]])
  ⟨raw.setArg 0 mods⟩


/-- Deterministic, user-writable name for one derived spec's worker definition, carrying the module and
    the ambient namespace it is declared in.

    Determined by the spec alone, so the name is stable across edits to the file and can be written out:
    a *proof* about a derived generator needs to name its subject.

    Carrying the declaration site is not cosmetic. The same spec is derived in more than one place:
    Cedar's worker for one spec sits at `_root_` in one module and under `Variant.TypeOfCheck` in
    another, and with one name for both a module that declares one and `open`s the other reads an
    unqualified reference as `Ambiguous term`. A name per declaration site resolves to the local copy.

    Uniqueness within a namespace: injective in exactly the data that determines the emitted *instance*,
    so two specs whose worker names collide are two specs that would emit the same instance anyway. -/
def specimenWorkerName (indName : Name) (outIdxs : List Nat) (ds : DeriveSort)
    (currNs : Name) (mod : Name) : Name :=
  let sort := match ds with
    | .Generator => "gen"
    | .Enumerator => "enum"
    | .Checker => "check"
    | .Theorem => "thm"
  let idxs := if outIdxs.isEmpty then "" else "_" ++ String.intercalate "_" (outIdxs.map toString)
  -- The declaration site is mangled into the *simple* name rather than used as a namespace prefix, and
  -- no `_root_` escaping is involved. A prefix cannot separate the copies: at the root the "qualified"
  -- name *is* the bare name, and `_root_` cannot be built into a `Name` (it is a syntactic escape, not a
  -- name component, so it survives in one position and not the other, giving
  -- `Unknown identifier _root_.Ns.foo`). Mangling makes the simple name itself unique per declaring
  -- namespace, so an unqualified reference resolves to the local copy and an imported copy simply has a
  -- different name.
  -- The tag carries BOTH the module and the ambient namespace. Module, because two *modules* routinely
  -- derive the same mode at the root (`TacticTest` and `DeriveSTLCGenerator` both derive `lookup`), and a
  -- module-independent name makes importing both fail with `environment already contains
  -- 'specimen_gen_lookup_1._sunfold'`. Namespace, because one module can derive the same mode in two
  -- namespaces (`WeightPrecomputeTest` does exactly that, in `Baseline` and `Precomputed`).
  let tag := (mod ++ currNs).toString.replace "." "_"
  Name.mkSimple s!"specimen_{sort}_{indName.toString.replace "." "_"}{idxs}__{tag}"

/-- Compile each SCC component's specs into `(def, instance)` command pairs.

    Builds one consistent name mapping per component (`compMeta`) and reuses it as the
    sibling list for every spec in that component — so cross-mode calls (e.g. the two
    modes of `typing` that call each other) resolve to the correct sibling. Returns the
    per-component compiled commands together with pretty-printed code for display.

    Shared by `derive_mutual` and the `specimen`/`specimen_test` tactic so both emit
    mutually-recursive components identically.
    Compile SCC components to `def`/`instance` syntax.
    `buildCodeMap` controls whether the generated commands are ALSO pretty-printed to
    strings (`compiledCodeMap`) — that map is only consumed by the rich HTML widget's
    "generated code" dropdowns, so we skip the (expensive) `ppCommand` calls when the
    widget is off. When `specimen.reportPhaseTimers` is set, logs a codegen-vs-pp
    time split so the two halves of the `codegen+pp` phase can be sized independently. -/
def compileSpecComponents (components : List (List SpecKey))
    (finalMemo : Std.HashMap SpecKey MemoEntry)
    (constraintMap : Std.HashMap SpecKey ParamConstraints := {})
    (buildCodeMap : Bool := true) (attrKind : AttributeKind := .global)
    : CommandElabM (Array (Array (SpecKey × Name) × Array (TSyntax `command) × Array (TSyntax `command))
                    × Std.HashMap SpecKey (String × String)) := do
  let reportTimers := Lean.Option.get (← getOptions) specimen.reportPhaseTimers
  -- `SPECIMEN_DUMP_CODE=<dir>`: write each derived definition, pretty-printed, and its component.
  let dumpDir? ← IO.getEnv "SPECIMEN_DUMP_CODE"
  let buildCodeMap := buildCodeMap || dumpDir?.isSome
  let mut codegenNs : Nat := 0
  let mut ppNs : Nat := 0
  let mut compiledComponents : Array (Array (SpecKey × Name) × Array (TSyntax `command) × Array (TSyntax `command)) := #[]
  let mut compiledCodeMap : Std.HashMap SpecKey (String × String) := {}
  let parallel := Lean.Option.get (← getOptions) specimen.parallelCodegen
  let mut pending : Array (Array (SpecKey × Name) × Array (SpecKey × Option (Task (Except Exception
      ((TSyntax `command × TSyntax `command) × MessageLog × Nat × Option (String × String)))))) := #[]
  for comp in components do
    -- Build the (key → globalName) mapping ONCE per component, then reuse it as the
    -- sibling list for every spec, so all specs agree on each other's names.
    let mut compMeta : Array (SpecKey × Name) := #[]
    for key in comp do
      let globalName := specimenWorkerName key.inductiveName key.outputIndices key.deriveSort
        (← getCurrNamespace) (← getMainModule)
      compMeta := compMeta.push (key, globalName)
    -- Under Basalt a producer's worker quantifies over its monad, so its type is in `Type 1` and a
    -- checker's in `Type`. Structural recursion over the block takes the first declaration's universe:
    -- a checker first fails it with "brecOn is type incorrect", so the producers go first.
    if Lean.Option.get (← getOptions) specimen.emitBasalt then
      let (checkers, producers) := compMeta.partition fun (k, _) =>
        k.deriveSort == .Checker || k.deriveSort == .Theorem
      compMeta := producers ++ checkers
    let compSiblings : List (Name × List Nat × Name × DeriveSort) :=
      compMeta.toList.map (fun (k, gn) => (k.inductiveName, k.outputIndices, gn, k.deriveSort))
    let mut defCmds : Array (TSyntax `command) := #[]
    let mut instCmds : Array (TSyntax `command) := #[]
    -- The component's floor functions first (`specimen.deriveFloors`): its workers' splits call them.
    if (← deriveFloorsOn) && Lean.Option.get (← getOptions) specimen.sizeSplit
        && Lean.Option.get (← getOptions) specimen.emitBasalt then
      for (key, globalName) in compMeta do
        let some (.done indSched) := finalMemo[key]? | continue
        if indSched.alreadyExists || key.deriveSort != .Generator then continue
        let tF0 ← IO.monoNanosNow
        let some (cmds, fallback) ← liftTermElabM (Specimen.DeriveFloors.floorCmds indSched globalName
            (compMeta.toList.map (·.1)))
          | do
            -- `floorCmds` gives none only for a relation with a type parameter
            if ← deriveFloorsRequested then
              logWarning m!"specimen.deriveFloors: no floor for the generator of {key.inductiveName}{key.outputIndices}: a relation with a type parameter \
                gets none, so its size split runs with floor 0 at every call"
            continue
        let tF1 ← IO.monoNanosNow
        -- The candidates in turn (refined, then plain); one that does not elaborate (its recursion
        -- not structural, say) is dropped, and if none does the floor is `0`.
        let saved ← get
        -- A candidate failed if it logged an error: counted, since the command may have logged some
        -- before it (another component's), which would otherwise hide its own.
        let errorCount (st : Command.State) : Nat := (st.messages.toList.filter (·.severity == .error)).length
        let before := errorCount saved
        let mut done := false
        let mut why : Array String := #[]
        for cand in cmds do
          for cmd in cand do elabCommand cmd
          -- Its unfolding equation too, which the floor's proofs rewrite by: Lean states it lazily,
          -- and cannot for some structural recursions.
          unless errorCount (← get) > before do
            let eqDef := mkIdent (globalName ++ `floor ++ `eq_def)
            elabCommand (← `(command| example := @$eqDef))
          if errorCount (← get) > before then
            let errs := (← get).messages.toList.filter (·.severity == .error) |>.drop before
            why := why ++ (← errs.mapM (·.data.toString)).toArray
            set saved
          else
            done := true; break
        unless done do
          for cmd in fallback do elabCommand cmd
          logWarning m!"specimen.deriveFloors: {globalName}.floor not derived ({"; ".intercalate why.toList}); \
            its calls get floor 0"
        -- A candidate that failed while a later one succeeded leaves a less exact floor: said under `reportTotal`,
        -- so that a change that breaks every certificate shows.
        if !why.isEmpty && done && Lean.Option.get (← getOptions) specimen.reportTotal then
          logInfo m!"specimen.deriveFloors: {globalName}.floor: {why.size} earlier candidate(s) did not elaborate \
            ({"; ".intercalate why.toList |>.take 300}); a less exact floor is used"
        if reportTimers && !why.isEmpty && done then
          timerLog s!"  floorfn {key.inductiveName}{key.outputIndices}: refined floor dropped: {("; ".intercalate why.toList).take 400}"
        if reportTimers then
          timerLog s!"  floorfn {key.inductiveName}{key.outputIndices}: derive {(tF1 - tF0) / 1000000} ms, elab {((← IO.monoNanosNow) - tF1) / 1000000} ms at {tF0 / 1000000}"
    -- The component's total workers (`specimen.emitTotal`), alongside the fuelled ones.
    if Lean.Option.get (← getOptions) specimen.emitTotal then
      let comp := compMeta.filterMap fun (key, gn) => match finalMemo[key]? with
        | some (.done s) => some (key, gn, s)
        | _ => none
      let tT0 ← IO.monoMsNow
      Specimen.DeriveTotal.deriveTotals comp compSiblings attrKind
      if reportTimers then
        timerLog s!"  totals {comp.toList.map fun (k, _, _) => s!"{k.inductiveName.getString!}{k.outputIndices}"}: {(← IO.monoMsNow) - tT0} ms"
    -- Each spec's code in a task of its own (`specimen.parallelCodegen`), started now that the
    -- component's floors, which the code calls, are in the environment the task copies.
    if parallel then
      let mut started : Array (SpecKey × Option (Task (Except Exception
          ((TSyntax `command × TSyntax `command) × MessageLog × Nat × Option (String × String))))) := #[]
      for (key, globalName) in compMeta do
        match finalMemo[key]? with
        | some (.done indSched) =>
          if indSched.alreadyExists then continue
          let specConstraints := constraintMap[key]?
          let act ← liftCoreM <| Core.wrapAsync (cancelTk? := none) fun (_ : Unit) => do
            modify fun st => { st with messages := {} }
            let t0 ← IO.monoNanosNow
            let r ← (compileInductiveSchedule indSched globalName compSiblings specConstraints).run'.run'
            let dt := (← IO.monoNanosNow) - t0
            if reportTimers then
              timerLog s!"  codegen {key.inductiveName}{key.outputIndices} {repr key.deriveSort}: {dt / 1000000} ms [{t0 / 1000000}..{(t0 + dt) / 1000000}] tid {← IO.getTID}"
            -- the rich widget's code view, printed here too
            let pp ← if buildCodeMap then
                let defStr ← try pure (← Lean.PrettyPrinter.ppCommand r.1).pretty
                  catch _ => pure "(failed to pretty-print def)"
                let instStr ← try pure (← Lean.PrettyPrinter.ppCommand r.2).pretty
                  catch _ => pure "(failed to pretty-print instance)"
                pure (some (defStr, instStr))
              else pure none
            return (r, (← get).messages, dt, pp)
          -- `wrapAsync` gives the task its own name generators but copies the next macro scope, so two
          -- tasks started from the same one would mint the same hygienic names: the next task starts a
          -- range later.
          liftCoreM <| modify fun st => { st with nextMacroScope := st.nextMacroScope + 1000000 }
          started := started.push (key, some (← (act ()).asTask))
        | _ => started := started.push (key, none)
      pending := pending.push (compMeta, started)
      continue
    for (key, globalName) in compMeta do
      match finalMemo[key]? with
      | some (.done indSched) =>
        if indSched.alreadyExists then continue
        try
          let specConstraints := constraintMap[key]?
          let tGen0 ← IO.monoNanosNow
          let (defCmd, instCmd) ← liftTermElabM <|
            compileInductiveSchedule indSched globalName compSiblings specConstraints
          codegenNs := codegenNs + ((← IO.monoNanosNow) - tGen0)
          if reportTimers then
            timerLog s!"  codegen {key.inductiveName}{key.outputIndices} {repr key.deriveSort}: {((← IO.monoNanosNow) - tGen0) / 1000000} ms"
          defCmds := defCmds.push defCmd
          instCmds := instCmds.push instCmd
          -- Pretty-print to strings only for the rich widget's code dropdowns.
          if buildCodeMap then
            let tPp0 ← IO.monoNanosNow
            let defStr ← liftTermElabM <| try
              let fmt ← Lean.PrettyPrinter.ppCommand defCmd
              pure fmt.pretty
            catch _ => pure "(failed to pretty-print def)"
            let instStr ← liftTermElabM <| try
              let fmt ← Lean.PrettyPrinter.ppCommand instCmd
              pure fmt.pretty
            catch _ => pure "(failed to pretty-print instance)"
            ppNs := ppNs + ((← IO.monoNanosNow) - tPp0)
            compiledCodeMap := compiledCodeMap.insert key (defStr, instStr)
        catch e =>
          logWarning m!"Failed to compile {key.inductiveName}{key.outputIndices}{repr key.deriveSort}: {e.toMessageData}"
      | some (.failed msg) =>
        -- A mode that is used or requested but failed to derive (e.g. a rule with no schedule).
        -- Report it: its callers would otherwise silently lack that rule.
        if ← isInductive key.inductiveName then
          let sort := match key.deriveSort with
            | .Generator => "generator" | .Enumerator => "enumerator" | .Checker => "checker" | .Theorem => "theorem"
          logError m!"No schedule found for {key.inductiveName}{key.outputIndices} {sort}: {msg}"
      | _ =>
        -- A non-inductive head (`LE.le`, `Not`, …) never has a schedule: the emitted code calls its
        -- `DecOpt` instance, which the existence check cannot always see with the arguments left open,
        -- and whose absence the call site reports itself.
        if ← isInductive key.inductiveName then
          logWarning m!"No schedule found for {key.inductiveName}{key.outputIndices}"
    compiledComponents := compiledComponents.push (compMeta, defCmds, instCmds)
  -- The parallel tasks' code, in the components' order.
  for (compMeta, started) in pending do
    let mut defCmds : Array (TSyntax `command) := #[]
    let mut instCmds : Array (TSyntax `command) := #[]
    for (key, t?) in started do
      match t? with
      | some t =>
        match ← IO.wait t with
        | .ok ((defCmd, instCmd), msgs, dt, pp?) =>
          for m in msgs.toList do logMessage m
          codegenNs := codegenNs + dt
          if let some pp := pp? then compiledCodeMap := compiledCodeMap.insert key pp
          defCmds := defCmds.push defCmd
          instCmds := instCmds.push instCmd
        | .error e =>
          logWarning m!"Failed to compile {key.inductiveName}{key.outputIndices}{repr key.deriveSort}: {e.toMessageData}"
      | none =>
        if ← isInductive key.inductiveName then
          -- as in the serial path: a mode that failed to derive is an error, so its callers do not
          -- silently lack that rule
          match finalMemo[key]? with
          | some (.failed msg) =>
            let sort := match key.deriveSort with
              | .Generator => "generator" | .Enumerator => "enumerator" | .Checker => "checker" | .Theorem => "theorem"
            logError m!"No schedule found for {key.inductiveName}{key.outputIndices} {sort}: {msg}"
          | _ => logWarning m!"No schedule found for {key.inductiveName}{key.outputIndices}"
    compiledComponents := compiledComponents.push (compMeta, defCmds, instCmds)
  if reportTimers then
    logInfo m!"⏱ codegen+pp split (ms): codegen {codegenNs / 1000000}, pp {ppNs / 1000000}{if buildCodeMap then "" else " (pp skipped: richOutput off)"}"
  if let some dir := dumpDir? then
    IO.FS.createDirAll dir
    let modName := (← getMainModule).toString
    let h ← IO.FS.Handle.mk (System.FilePath.mk dir / "components.jsonl") .append
    for (compMeta, _, _) in compiledComponents do
      let mut members : Array Json := #[]
      for (key, gn) in compMeta do
        let some (defStr, instStr) := compiledCodeMap[key]? | continue
        IO.FS.writeFile (System.FilePath.mk dir / s!"{gn}.lean") (defStr ++ "\n\n" ++ instStr ++ "\n")
        members := members.push (Json.mkObj [("name", toJson gn.toString),
          ("sort", toJson (toString (repr key.deriveSort))),
          ("defLines", toJson (defStr.splitOn "\n").length),
          ("instLines", toJson (instStr.splitOn "\n").length)])
      unless members.isEmpty do
        h.putStrLn (Json.compress (Json.mkObj [("module", toJson modName), ("members", Json.arr members)]))
  return (compiledComponents, compiledCodeMap)

/-- A per-component timing line. Lean captures a command's standard streams until the command ends, so
    to watch a long `derive_mutual` the line also goes, as it happens, to the file `SPECIMEN_TIMER_LOG`
    names. -/
private def timerLine (line : String) : CommandElabM Unit := do
  logInfo line
  timerLog line

/-- A call of a soundness hook, recorded by `specimen.deferSound` for `#specimen_sound_replay`: a
component's generators (or enumerators, proved like them), its enumerators' searches, or its
checkers with the enumerators of their block. -/
inductive SoundCall where
  | gens (gs : Array (Name × Name × List Nat))
  | search (ens : Array Name)
  | check (withEns : Array (Name × Name × List Nat)) (cks : Array (Name × Name))
  /-- a component's generators' floors' lower bounds (`specimen.deriveFloors`), which need what
      the earlier steps prove -/
  | floors (gs : Array (Name × Name × List Nat))
  deriving Inhabited

/-- The soundness steps `specimen.deferSound` recorded, in order. -/
initialize specimenSoundCallsExt : SimplePersistentEnvExtension SoundCall (Array SoundCall) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s.push e
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- Run a recorded soundness step, with the theorems proved so far. A worker whose law is already in the
environment is left out, so replaying a derivation twice (a file that replays after importing one that
did) declares nothing again; the search hook leaves out its own the same way. -/
def runSoundCall (c : SoundCall) (soundNames : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  match c with
  | .gens gs =>
    let gs := gs.filter fun (w, _, _) => !env.contains (w ++ `sound)
    unless gs.isEmpty do
      if let some h ← specimenSoundHook.get then h gs soundNames
  | .search ens => if let some h ← specimenEnumSoundHook.get then h ens soundNames
  | .check w cks =>
    let w := w.filter fun (n, _, _) => !env.contains (n ++ `sound)
    let cks := cks.filter fun (n, _) => !env.contains (n ++ `checkSound)
    unless cks.isEmpty do
      if let some h ← specimenCheckSoundHook.get then h w cks soundNames
  | .floors gs => if let some h ← specimenFloorHook.get then h gs

/-- The workers a soundness step is about. -/
def soundCallWorkers : SoundCall → Array Name
  | .gens gs => gs.map (·.1)
  | .search ens => ens
  | .check w cks => w.map (·.1) ++ cks.map (·.1)
  | .floors gs => gs.map (·.1)

/-- The theorems a soundness step proves, those it did. -/
def soundCallNames (c : SoundCall) (env : Environment) : Array Name :=
  let ws := soundCallWorkers c
  let cands := ws.foldl (fun acc w => acc ++ #[w ++ `sound, w ++ `checkSound, w ++ `searchFinds,
    w ++ `searchSound, w ++ `floorSound]) #[]
  cands.filter env.contains

/-- The soundness steps some module replayed already (`#specimen_sound_replay`), by step kind and
workers: a file that imports one replay and replays another derivation's steps runs only those. -/
initialize specimenSoundReplayedExt : SimplePersistentEnvExtension String (Std.HashSet String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => s.insert e
    addImportedFn := fun as => as.foldl (fun s a => a.foldl (fun s e => s.insert e) s) {} }

/-- A soundness step's key for `specimenSoundReplayedExt`. -/
def soundCallKey (c : SoundCall) : String :=
  let kind := match c with | .gens .. => "gens" | .search .. => "search" | .check .. => "check" | .floors .. => "floors"
  kind ++ ":" ++ ",".intercalate ((soundCallWorkers c).toList.map toString)

/-- `#specimen_sound_replay`: the soundness steps an imported `derive_mutual` recorded
(`specimen.deferSound`), run here in order. -/
syntax "#specimen_sound_replay" : command

elab_rules : command
  | `(#specimen_sound_replay) => do
    let calls := specimenSoundCallsExt.getState (← getEnv)
    let mut soundNames : Array Name := #[]
    for (w, _) in Specimen.derivedWorkers (← getEnv) do
      for suffix in [`sound, `checkSound, `searchSound, `searchFinds] do
        if (← getEnv).contains (w ++ suffix) then soundNames := soundNames.push (w ++ suffix)
    -- The steps imported replays ran: a step recorded twice (a search run again once the soundness it
    -- reads is proved) runs both times here.
    let done := specimenSoundReplayedExt.getState (← getEnv)
    let floors := Lean.Option.get (← getOptions) specimen.replayFloors
    for c in calls do
      let key := soundCallKey c
      if done.contains key then continue
      if !floors && c matches .floors .. then continue
      let t0 ← IO.monoMsNow
      runSoundCall c soundNames
      timerLog s!"sound {key.take 120}: {(← IO.monoMsNow) - t0} ms"
      modifyEnv (specimenSoundReplayedExt.addEntry · key)
      for n in soundCallNames c (← getEnv) do
        unless soundNames.contains n do soundNames := soundNames.push n

/-- `#specimen_prove_floors i of n`: every `n`-th of the floors' proofs the imported derivations
recorded (`specimen.deferSound`), from the `i`-th, that no imported file proved: a soundness replay
run with `specimen.replayFloors` off leaves them to files Lake checks in parallel. -/
syntax "#specimen_prove_floors " num &" of " num : command

elab_rules : command
  | `(#specimen_prove_floors $i of $n) => do
    let done := specimenSoundReplayedExt.getState (← getEnv)
    let floors := (specimenSoundCallsExt.getState (← getEnv)).filter (· matches .floors ..)
    let mut k := 0
    for c in floors do
      if k % n.getNat == i.getNat && !done.contains (soundCallKey c) then
        let t0 ← IO.monoMsNow
        runSoundCall c #[]
        modifyEnv (specimenSoundReplayedExt.addEntry · (soundCallKey c))
        timerLog s!"floors {k}: {(← IO.monoMsNow) - t0} ms"
      k := k + 1

/-- Emit compiled SCC components: each multi-def component as a single `mutual … end`
    block, single defs directly, followed by their instances at the given visibility. -/
def emitSpecComponents
    (compiledComponents : Array (Array (SpecKey × Name) × Array (TSyntax `command) × Array (TSyntax `command)))
    (attrKind : AttributeKind) (roots : List (Name × List Nat × DeriveSort) := []) : CommandElabM Unit := do
  let basalt := Lean.Option.get (← getOptions) specimen.emitBasalt
  -- The laws are about the Basalt reading of the code: without it there is nothing to prove them of.
  if Lean.Option.get (← getOptions) specimen.emitSound && !basalt then
    throwError "specimen.emitSound has no effect without specimen.emitBasalt: the laws are about the \
      Basalt reading of the derived code. Set specimen.emitBasalt, or turn specimen.emitSound off."
  if Lean.Option.get (← getOptions) specimen.emitComplete && !basalt then
    throwError "specimen.emitComplete has no effect without specimen.emitBasalt: the laws are about the \
      Basalt reading of the derived code. Set specimen.emitBasalt, or turn specimen.emitComplete off."
  let deferSound := Lean.Option.get (← getOptions) specimen.deferSound
  let dispatch (c : SoundCall) (names : Array Name) : CommandElabM Unit :=
    if deferSound then modifyEnv (specimenSoundCallsExt.addEntry · c) else runSoundCall c names
  let sound ← if basalt && Lean.Option.get (← getOptions) specimen.emitSound then
      match ← specimenSoundHook.get with
      | some hook => pure (some hook)
      | none => throwError "specimen.emitSound needs `import Specimen.Correctness.SoundOf`"
    else pure none
  -- the enumerators' and checkers' soundness hooks, needed when the derivation has either: without
  -- them their laws would be left out, and nothing downstream says which are missing
  if sound.isSome then
    let sorts := compiledComponents.toList.flatMap fun (m, _, _) => m.toList.map (·.1.deriveSort)
    if sorts.contains .Enumerator && (← specimenEnumSoundHook.get).isNone then
      throwError "specimen.emitSound with an enumerator needs `import Specimen.Correctness.EnumSoundOf`"
    if sorts.contains .Checker && (← specimenCheckSoundHook.get).isNone then
      throwError "specimen.emitSound with a checker needs `import Specimen.Correctness.CheckSoundOf`"
  let complete ← if basalt && Lean.Option.get (← getOptions) specimen.emitComplete then
      match ← specimenCompleteHook.get with
      | some hook => pure (some hook)
      | none => throwError "specimen.emitComplete needs `import Specimen.Correctness.CompleteOf`"
    else pure none
  -- A worker is declared in the current namespace; one from an earlier command may be elsewhere.
  let declared (w : Name) : CommandElabM Name := do
    let w' := (← getCurrNamespace) ++ w
    return if (← getEnv).contains w' then w' else w
  -- The soundness theorems so far, the facts for the next component's proofs.
  let mut soundNames : Array Name := #[]
  -- The laws of producers an earlier command derived, possibly in another namespace or module: a
  -- component that reuses its instance calls its worker, whose name this command cannot predict.
  if sound.isSome then
    for (w, _) in Specimen.derivedWorkers (← getEnv) do
      for suffix in [`sound, `checkSound, `searchSound] do
        if (← getEnv).contains (w ++ suffix) then soundNames := soundNames.push (w ++ suffix)
  -- A component's definitions and instances.
  let emitDefs (compMeta : Array (SpecKey × Name)) (defCmds instCmds : Array (TSyntax `command)) :
      CommandElabM Unit := do
    -- A dependency derived under Basalt although a hand-written Plausible instance exists: the derived
    -- code needs a `BacktrackGenFor`, so the hand-written generator is not the one that runs. Said here,
    -- before the derived instances exist, because the scheduler's search discards its own messages.
    if basalt then
      for (key, _) in compMeta do
        -- (a root is the mode the user asked for: deriving it is no bypass)
        let isRoot := roots.contains (key.inductiveName, key.outputIndices, key.deriveSort)
        if (key.deriveSort == .Generator || key.deriveSort == .Enumerator) && !isRoot then
          -- A `BacktrackGenFor` (`EnumFor`) also satisfies the Plausible check, through the bridge, so a
          -- hand-written Plausible instance is bypassed only when no Basalt instance exists yet.
          let bypassed ← liftTermElabM do
            try pure ((← instanceExistsFor key (plausible := true)) && !(← instanceExistsFor key))
            catch _ => pure false
          if bypassed then
            let (old, new, what) := if key.deriveSort == .Generator
              then ("ArbitrarySizedSuchThat", "BacktrackGenFor", "generator")
              else ("EnumSizedSuchThat", "EnumFor", "enumerator")
            logWarning m!"{key.inductiveName} has an `{old}` instance but no `{new}` instance, which \
              code derived under `specimen.emitBasalt` calls. Deriving one instead; to keep the \
              hand-written {what}, give it a `{new}` counterpart."
    let tDef ← IO.monoNanosNow
    let nc := Lean.Option.get (← getOptions) specimen.noncomputableDefs
    let defCmds := if nc then defCmds.map markNoncomputable else defCmds
    -- (no info trees for the derived code: the whole derivation is one command, whose trees would
    -- grow with every component, and nothing reads them)
    let noInfo := (← IO.getEnv "SPECIMEN_DEFS_INFO").isNone
    let elabC (c : TSyntax `command) : CommandElabM Unit :=
      if noInfo then withEnableInfoTree false (elabCommand c) else elabCommand c
    if defCmds.size > 1 then
      elabC (← `(command| mutual $defCmds* end))
    else
      elabC defCmds[0]!
    let visibility := Specimen.WorkerVisibility.ofAttrKind attrKind (← getCurrNamespace) (← getMainModule)
    let allSorts := Lean.Option.get (← getOptions) specimen.completeAllSorts
    for (key, w) in compMeta do
      modifyEnv (Specimen.specimenWorkerExt.addEntry ·
        (← declared w, { sort := key.deriveSort, rel := key.inductiveName, outs := key.outputIndices,
                         visibility, soundAsked := sound.isSome,
                         completeAsked := complete.isSome && (key.deriveSort == .Generator || allSorts) }))
    let tInst ← IO.monoNanosNow
    for instCmd in instCmds do
      let c := setInstanceVisibility instCmd attrKind
      elabC (if nc then markNoncomputable c else c)
    if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
      timerLog s!"  defs {compMeta.toList.map (·.1.inductiveName)} ({defCmds.size}): {((← IO.monoNanosNow) - tDef) / 1000000} ms (defs {(tInst - tDef) / 1000000}, instances {((← IO.monoNanosNow) - tInst) / 1000000})"
  -- Proving in parallel, every definition first: adding one waits for the kernel to have checked every
  -- proof started before it, so definitions after a component's proofs would wait for them.
  let defsFirst := sound.isSome && Lean.Option.get (← getOptions) specimen.parallelProofs
  if defsFirst then
    for (compMeta, defCmds, instCmds) in compiledComponents do
      unless defCmds.isEmpty do emitDefs compMeta defCmds instCmds
  for (compMeta, defCmds, instCmds) in compiledComponents do
    -- A component derived before, by an earlier command, has its theorems already if it was proved.
    for (_, w) in compMeta do
      for suffix in [`sound, `checkSound, `searchFinds, `searchSound] do
        let s := (← declared w) ++ suffix
        if (← getEnv).contains s && !soundNames.contains s then
          soundNames := soundNames.push s
    if defCmds.isEmpty then continue
    unless defsFirst do emitDefs compMeta defCmds instCmds
    -- A mutual block of checkers with the enumerators they search with, which call them back: each
    -- needs the other's law, so the enumerators are proved sound with the checkers, in one induction,
    -- after their searches' `searchFinds`, which does not.
    let joint := defCmds.size > 1 && compMeta.any (·.1.deriveSort == .Checker) &&
      compMeta.any (·.1.deriveSort == .Enumerator)
    -- A derived enumerator is a generator read at another monad: it is proved sound at `SGen` alike,
    -- apart from the generators, so that one that does not close cannot take them down with it.
    if sound.isSome && !joint then
      let ens ← (compMeta.filter fun (k, _) => k.deriveSort == .Enumerator).mapM fun (k, w) =>
        return (← declared w, k.inductiveName, k.outputIndices)
      let ens ← ens.filterM fun (w, _, _) => return !(← getEnv).contains (w ++ `sound)
      unless ens.isEmpty do
        dispatch (.gens ens) soundNames
        for (w, _, _) in ens do
          if (← getEnv).contains (w ++ `sound) then soundNames := soundNames.push (w ++ `sound)
    if sound.isSome then
      let gens ← (compMeta.filter fun (k, _) => k.deriveSort == .Generator).mapM fun (k, w) =>
        return (← declared w, k.inductiveName, k.outputIndices)
      let gens ← gens.filterM fun (w, _, _) => return !(← getEnv).contains (w ++ `sound)
      unless gens.isEmpty do
        if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
          timerLog s!"▶ sound {gens.toList.map (·.2.1)} ({soundNames.size} facts)"
        let t0 ← IO.monoNanosNow
        dispatch (.gens gens) soundNames
        if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
          let proved := (← getEnv).contains (gens[0]!.1 ++ `sound)
          timerLine s!"⏱ sound {gens[0]!.2.1} ({gens.size} workers): {((← IO.monoNanosNow) - t0) / 1000000} ms{if proved then "" else " NOT PROVED"}"
        for (w, _, _) in gens do
          if (← getEnv).contains (w ++ `sound) then soundNames := soundNames.push (w ++ `sound)
    if sound.isSome then
      if (← specimenEnumSoundHook.get).isSome then
        let ens ← (compMeta.filter fun (k, _) => k.deriveSort == .Enumerator).mapM fun (_, w) => declared w
        let ens ← ens.filterM fun w => return !(← getEnv).contains (w ++ `searchFinds)
        unless ens.isEmpty do
          let t0 ← IO.monoNanosNow
          dispatch (.search ens) soundNames
          if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
            let proved := (← getEnv).contains (ens[0]! ++ `searchFinds)
            timerLine s!"⏱ search {ens[0]!} ({ens.size} workers): {((← IO.monoNanosNow) - t0) / 1000000} ms{if proved then "" else " NOT PROVED"}"
          for w in ens do
            for suffix in [`searchFinds, `searchSound] do
              if (← getEnv).contains (w ++ suffix) then soundNames := soundNames.push (w ++ suffix)
    -- The checkers, after the enumerators they search with; the generators of later components use
    -- their laws.
    if sound.isSome then
      if (← specimenCheckSoundHook.get).isSome then
        let cks ← (compMeta.filter fun (k, _) => k.deriveSort == .Checker).mapM fun (k, w) =>
          return (← declared w, k.inductiveName)
        let cks ← cks.filterM fun (w, _) => return !(← getEnv).contains (w ++ `checkSound)
        let withEns ← if joint then
            let ens ← (compMeta.filter fun (k, _) => k.deriveSort == .Enumerator).mapM fun (k, w) =>
              return (← declared w, k.inductiveName, k.outputIndices)
            ens.filterM fun (w, _, _) => return !(← getEnv).contains (w ++ `sound)
          else pure #[]
        unless cks.isEmpty do
          let t0 ← IO.monoNanosNow
          dispatch (.check withEns cks) soundNames
          if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
            let proved := (← getEnv).contains (cks[0]!.1 ++ `checkSound)
            timerLine s!"⏱ check {cks[0]!.2} ({cks.size} workers): {((← IO.monoNanosNow) - t0) / 1000000} ms{if proved then "" else " NOT PROVED"}"
          for (w, _) in cks do
            if (← getEnv).contains (w ++ `checkSound) then soundNames := soundNames.push (w ++ `checkSound)
          for (w, _, _) in withEns do
            if (← getEnv).contains (w ++ `sound) then soundNames := soundNames.push (w ++ `sound)
          -- the enumerators' searches' soundness, which needed theirs
          if joint then
            if (← specimenEnumSoundHook.get).isSome then
              let ens ← (compMeta.filter fun (k, _) => k.deriveSort == .Enumerator).mapM fun (_, w) => declared w
              let ens ← ens.filterM fun w => return !(← getEnv).contains (w ++ `searchSound)
              unless ens.isEmpty do dispatch (.search ens) soundNames
              for w in ens do
                if (← getEnv).contains (w ++ `searchSound) then soundNames := soundNames.push (w ++ `searchSound)
    if (← deriveFloorsOn) && sound.isSome then
      let gens ← (compMeta.filter fun (k, _) => k.deriveSort == .Generator).mapM fun (k, w) =>
        return (← declared w, k.inductiveName, k.outputIndices)
      let gens ← gens.filterM fun (w, _, _) => do
        let env ← getEnv
        return env.contains (w ++ `floor) && !env.contains (w ++ `floorSound)
      -- as for the soundness hooks: without it the floors would go unproved, and nothing would say so
      let hook? ← specimenFloorHook.get
      if !gens.isEmpty && hook?.isNone then
        throwError "specimen.emitSound with derived floors needs `import Specimen.Correctness.FloorOf`"
      if let some hook := hook? then
        unless gens.isEmpty do
          let t0 ← IO.monoNanosNow
          -- under `specimen.deferSound` the floors' proofs wait for the replay, like the soundness
          -- they read
          if deferSound then modifyEnv (specimenSoundCallsExt.addEntry · (.floors gens)) else hook gens
          if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
            let env ← getEnv
            let notProved := gens.filter fun (w, _, _) => !env.contains (w ++ `floorSound)
            timerLine s!"⏱ floor {gens[0]!.2.1} ({gens.size} workers): {((← IO.monoNanosNow) - t0) / 1000000} ms{if notProved.isEmpty then "" else s!" NOT PROVED for {notProved.size}"}"
    if let some hook := complete then
      let allSorts := Lean.Option.get (← getOptions) specimen.completeAllSorts
      let gens ← (compMeta.filter fun (k, _) => k.deriveSort == .Generator ||
          (allSorts && (k.deriveSort == .Enumerator || k.deriveSort == .Checker))).mapM fun (k, w) =>
        return (← declared w, k.inductiveName, k.outputIndices)
      let gens ← gens.filterM fun (w, _, _) => return !(← getEnv).contains (w ++ `complete)
      unless gens.isEmpty do hook gens

/-- For `SPECIMEN_EXPLAIN_INF`: why the finiteness of mode `k` is false — the first step whose
    value is false, with the finiteness of the modes it uses, or the mode-level reason. -/
private def explainInfinite (m : Std.HashMap SpecKey MemoEntry) (k : SpecKey) : MetaM MessageData := do
  let dep := Specimen.finiteness.read m
  match m[k]? with
  | some (MemoEntry.done s) =>
    let mut out : Array MessageData := #[]
    for (c, (steps, sort)) in s.baseSchedules ++ s.recSchedules do
      for st in steps do
        let v ← Specimen.finiteness.sched
          (fun k' => if k' == k then pure ⟨true⟩ else dep k') ([st], sort)
        unless v.finite do
          let ds ← (Specimen.ModeProperty.stepDeps st).mapM fun d => do
            return m!"{d.inductiveName}{d.outputIndices}/{repr d.deriveSort}={(← dep d).finite}"
          out := out.push m!"<{c}: {toString (repr st) |>.take 160} uses {ds}>"
    if let some (.inductInfo iv) := (← getEnv).find? s.key.inductiveName then
      let scheduled := (s.baseSchedules ++ s.recSchedules).map (·.1)
      for c in iv.ctors do unless scheduled.contains c do out := out.push m!"<unscheduled {c}>"
    let st := Specimen.SizeChange.selfTerminates (← getEnv) s (← Specimen.typeArgNames s)
    out := out.push m!"<selfTerminates={st}>"
    return MessageData.joinSep out.toList " "
  | some (MemoEntry.failed _) => return m!"failed"
  | _ => return m!"no entry"

/-- Under `specimen.emitTotal`, computes the finiteness (`Specimen.finiteness`) of every derived
    checker and enumerator mode (and generator mode, under `specimen.preferTotal`) as a greatest
    fixpoint, starting from all finite.

    A mode whose chosen schedule reads as unbounded chose it before that was known, so it is
    re-derived; it is infinite only if it still reads so, and then the modes using it are checked
    again. Modes already infinite that use a newly infinite one are re-derived once the finite ones
    settle, if the roots still reach them. A fixpoint through the chosen schedules alone would not do:
    a cycle with one member on an infinite schedule would be infinite throughout. -/
private def finitenessFixpoint (memo : IO.Ref (Std.HashMap SpecKey MemoEntry)) (roots : List SpecKey) :
    CommandElabM Unit := do
  let gens := Lean.Option.get (← getOptions) specimen.preferTotal
  let isTotalKey (k : SpecKey) (e : MemoEntry) : Bool := match e with
    | MemoEntry.done s => !s.alreadyExists &&
        (k.deriveSort == .Checker || k.deriveSort == .Enumerator || (gens && k.deriveSort == .Generator))
    | _ => false
  let finiteIn (m : Std.HashMap SpecKey MemoEntry) (k : SpecKey) : Bool := match m[k]? with
    | some (MemoEntry.done s) => ((Specimen.finiteness.stored s).getD ⟨true⟩).finite
    | _ => true
  let mut pending := (← memo.get).toList.filterMap fun (k, e) => if isTotalKey k e then some k else none
  -- Reset to finite: a value stored when a derivation finished may have read modes that finished
  -- later, so a mode found infinite then may have had a finite alternative.
  for k in pending do Specimen.finiteness.store memo k ⟨true⟩
  Specimen.knownInfinite.set {}
  let mut rederived : Nat := 0
  -- Infinite modes whose schedules use a mode found infinite since; re-derived once the finite
  -- modes settle (an infinite mode's choice changes no other mode's value).
  let mut stale : Array SpecKey := #[]
  let mut converged := false
  for round in [:64] do
    let mut found : List SpecKey := []
    let keysBefore : Std.HashSet SpecKey := .ofList ((← memo.get).toList.map (·.1))
    for k in pending do
      let m ← memo.get
      let wasFinite := finiteIn m k
      let mut reuse : Option (InductiveSchedule × List Name) := none
      if wasFinite then
        let v ← liftTermElabM <| Specimen.finiteness.ofEntry (Specimen.finiteness.read m) k m[k]?
        if v.finite then continue
        -- Only the constructors whose schedules read unbounded need choosing again; the mode-level
        -- refinements (a constructor unscheduled, no self-termination) need all of them.
        if let some (MemoEntry.done s) := m[k]? then
          let dep := Specimen.finiteness.read m
          let mut bad : List Name := []
          for (c, schedule) in s.baseSchedules ++ s.recSchedules do
            let v ← liftTermElabM <|
              Specimen.finiteness.sched (fun k' => if k' == k then pure ⟨true⟩ else dep k') schedule
            unless v.finite do bad := c :: bad
          unless bad.isEmpty do reuse := some (s, bad)
      let tR ← IO.monoMsNow
      let _ ← liftTermElabM <| deriveBestInductiveSchedule k memo (reuse := reuse) (refresh := true)
      timerLog s!"  fixpoint round {round} rederive {k.inductiveName}{k.outputIndices} {repr k.deriveSort} (was finite {wasFinite}, redo {(reuse.map (·.2.length))}): {(← IO.monoMsNow) - tR} ms"
      rederived := rederived + 1
      let m ← memo.get
      -- Read again: the search stored a value computed with its own entry unknown.
      let v ← liftTermElabM <| Specimen.finiteness.ofEntry (Specimen.finiteness.read m) k m[k]?
      Specimen.finiteness.store memo k v
      if wasFinite && !v.finite then found := k :: found
      -- No schedule makes it finite, so choose again without `unbounded`, which only pays off for
      -- a mode that can be finite.
      if k.deriveSort == .Generator && !v.finite && !(← Specimen.knownInfinite.get).contains k then
        Specimen.knownInfinite.modify (·.insert k)
        memo.modify (·.erase k)
        let tR ← IO.monoMsNow
        let _ ← liftTermElabM <| deriveBestInductiveSchedule k memo
        timerLog s!"  fixpoint round {round} rederive-known-infinite {k.inductiveName}{k.outputIndices}: {(← IO.monoMsNow) - tR} ms"
        rederived := rederived + 1
        let v ← liftTermElabM <| Specimen.finiteness.ofEntry (Specimen.finiteness.read (← memo.get)) k (← memo.get)[k]?
        Specimen.finiteness.store memo k v
        if v.finite then Specimen.knownInfinite.modify (·.erase k)
    let m ← memo.get
    -- Modes that use one just found infinite, and modes a re-derivation brought in: the finite ones
    -- are checked next round, the infinite ones become stale.
    let users := m.toList.filterMap fun (k, e) =>
      if isTotalKey k e && (!keysBefore.contains k || match e with
        | MemoEntry.done s => (s.baseSchedules ++ s.recSchedules).any fun (_, (steps, _)) =>
            steps.any fun st => (Specimen.ModeProperty.stepDeps st).any found.contains
        | _ => false)
      then some k else none
    pending := users.filter (finiteIn m)
    for k in users do
      unless finiteIn m k || stale.contains k do stale := stale.push k
    if pending.isEmpty && !stale.isEmpty then
      -- Only the stale modes the roots reach under the current schedules; the rest wait until a
      -- refreshed schedule reaches them.
      let mut reach : Std.HashSet SpecKey := {}
      for r in roots do reach := collectUsedDeps r m reach
      pending := (stale.filter reach.contains).toList
      stale := stale.filter (!reach.contains ·)
    if Lean.Option.get (← getOptions) specimen.reportTotal then
      logInfo m!"specimen.emitTotal: finiteness round {round + 1}: {found.length} found infinite, \
        {pending.length} to check, {rederived} re-derived so far"
    if pending.isEmpty then
      converged := true
      break
  -- Not unsound (a mode wrongly marked finite then fails to get its total worker, one wrongly marked
  -- infinite loses it), but the values are half-updated, and nothing else would say so.
  unless converged do
    logWarning m!"specimen.emitTotal: the finiteness fixpoint did not converge in 64 rounds, so some \
      modes may lack a total worker they could have"
  -- `SPECIMEN_EXPLAIN_INF=<pattern>`: say why each matching mode was found infinite
  if let some pat := (← IO.getEnv "SPECIMEN_EXPLAIN_INF") then
    let m ← memo.get
    for (k, e) in m.toList do
      if isTotalKey k e && !(finiteIn m k) && ((toString k.inductiveName).splitOn pat).length > 1 then
        logInfo m!"[explain-inf] {k.inductiveName}{k.outputIndices}/{repr k.deriveSort}: {← liftTermElabM <| explainInfinite m k}"
  Specimen.knownInfinite.set {}

/-- Settle the properties of derived modes the scorer reads, and the schedules chosen by them: the
    finiteness of each mode under `specimen.emitTotal` (`finitenessFixpoint`), and whether it invents its
    output (`Specimen.solveInventsOutput`), which every scorer bundle reads for checkers and enumerators,
    with or without `specimen.emitTotal`.

    A mode is scored again only if its scoring read an invention value that turned out wrong
    (`inventionReads`), which takes a cycle: most derivations score nothing again. The modes are taken in
    the order of their names, not the memo's. -/
def settleModes (memo : IO.Ref (Std.HashMap SpecKey MemoEntry)) (roots : List SpecKey) :
    CommandElabM Unit := do
  if specimen.emitTotal.get (← getOptions) then finitenessFixpoint memo roots
  for _ in [:64] do
    let m ← memo.get
    let inventing ← liftTermElabM <| Specimen.solveInventsOutput m
    for (k, entry) in m.toList do
      let value := inventing.contains k
      if Specimen.storedInvention (some entry) != value then
        Specimen.inventsOutput.store memo k ⟨value⟩
    let reads ← (inventionReads.get : IO _)
    let stale := m.toList.filterMap fun (k, entry) => match entry with
      | .done s =>
        if !s.alreadyExists && (reads.getD k {}).toList.any fun (dep, values) =>
            values.contains !(inventing.contains dep)
        then some k else none
      | _ => none
    if stale.isEmpty then return
    for k in stale.toArray.qsort (fun a b => toString (repr a) < toString (repr b)) do
      let _ ← liftTermElabM <| deriveBestInductiveSchedule k memo (refresh := true)
    if specimen.emitTotal.get (← getOptions) then finitenessFixpoint memo roots
  logWarning "specimen: the output invention of the derived modes did not settle in 64 rounds, so some \
    checkers and enumerators may be scored by a wrong value"

@[command_elab mutual_deriver]
def elabDeriveMutual : CommandElab := fun stx => do
  (resetDerivationCaches : IO Unit)
  -- not left on by a derivation that threw
  (Specimen.totalInstanceCache.set none : IO Unit)
  -- Floors are for the size split, and derived for Basalt generators: without either there are none.
  -- (Only when the user asked for them: they are on by default, and a default is not an error.)
  if ← deriveFloorsRequested then
    unless Lean.Option.get (← getOptions) specimen.sizeSplit do
      throwError "specimen.deriveFloors has no effect without specimen.sizeSplit: the floors are for the \
        size split. Set specimen.sizeSplit, or turn specimen.deriveFloors off."
    unless Lean.Option.get (← getOptions) specimen.emitBasalt do
      throwError "specimen.deriveFloors has no effect without specimen.emitBasalt: only Basalt generators \
        split their size. Set specimen.emitBasalt, or turn specimen.deriveFloors off."
  let attrKind ← liftMacroM (Lean.Elab.toAttributeKind stx[0])
  let specEntries := stx[2].getSepArgs
  -- `specimen.emitBasalt` is on by default, but a file that does not import `Specimen.Basalt` cannot name
  -- the classes the code is emitted against: unless the user set the option, it derives for Plausible.
  let basaltOff ← do
    let o ← getOptions
    pure (specimen.emitBasalt.get o && !o.contains `specimen.emitBasalt
      && ((← getEnv).getModuleIdx? `Specimen.BasaltBridge).isNone)
  withScope (fun scope =>
      let o := scope.opts.set `specimen.multiOutput true
      { scope with opts := if basaltOff then o.setBool `specimen.emitBasalt false else o }) do

      -- Step 1: Parse all specs to get (inductiveName, outputIdxs, deriveSort) and assign global def names
      let mut specMeta : Array (Name × List Nat × Name × DeriveSort) := #[]
      for i in [:specEntries.size] do
        let entry := specEntries[i]!
        -- Parse the optional sort keyword from the mutualEntry syntax
        let (deriveSort, termStx) : DeriveSort × (TSyntax `term) := Id.run do
          let children : Array Syntax := entry.getArgs
          -- mutualEntry = ("generator" | "enumerator" | "checker")? term
          -- If keyword present: children[0] is the keyword, children[1] is the term
          -- If no keyword: children[0] is empty, children[1] is the term (or just the term)
          if children.size >= 2 then
            let kw : Syntax := children[0]!
            let tm : Syntax := children[1]!
            if kw.isOfKind `null && kw.getArgs.isEmpty then
              (.Generator, ⟨tm⟩)
            else
              let sort := if kw.getArgs.any (fun a => a.getKind == `token.checker) then .Checker
                else if kw.getArgs.any (fun a => a.getKind == `token.enumerator) then .Enumerator
                else .Generator
              (sort, ⟨tm⟩)
          else
            (.Generator, ⟨entry⟩)
        let (indName, outIdxs) ← liftTermElabM do
          let e ← elabTerm termStx .none
          lambdaTelescope e fun _args body => do
            peelExistentialsAux body #[] #[] fun innerBody outVars _outTypes => do
              innerBody.withApp fun ind indArgs => do
                if !ind.isConst then throwError "Expected constant in derive_mutual spec"
                let indName := ind.constName!
                let outputFVars := outVars.map Expr.fvarId!
                let mut idxs : Array Nat := #[]
                for j in [:indArgs.size] do
                  if indArgs[j]!.isFVar && outputFVars.contains indArgs[j]!.fvarId! then
                    idxs := idxs.push j
                return (indName, idxs.toList)
        let globalName := specimenWorkerName indName outIdxs deriveSort
          (← getCurrNamespace) (← getMainModule)
        specMeta := specMeta.push (indName, outIdxs, globalName, deriveSort)

      -- Auto-derive: recursively discover and derive all transitive dependencies
      Specimen.rootModes.set (specMeta.toList.map fun (n, outs, _, _) => (n, outs))
      -- Step 2: Derive schedules (auto-derive discovers transitive deps, or manual mode)
      let autoDerive := Lean.Option.get (← getOptions) specimen.autoDeriveDeps
      if autoDerive then
        let memo ← IO.mkRef ({} : Std.HashMap SpecKey MemoEntry)
        let tStart ← IO.monoMsNow
        -- The search adds no declaration, so the instances in scope hold still through it.
        (Specimen.totalInstanceCache.set (some {}) : IO Unit)
        -- Recursively derive schedules for all user specs (populates memo with all deps)
        for (indName, outIdxs, _, ds) in specMeta do
          let key : SpecKey := { inductiveName := indName, outputIndices := outIdxs, deriveSort := ds }
          let _ ← liftTermElabM <| deriveBestInductiveSchedule key memo
        -- `specimen.cycleFixpoint`: a cycle's members were chosen against a placeholder for the mode
        -- then in progress, and its root against them; re-derive them all, each reading the others
        -- at their derived scores, until no score changes.
        let rounds := Lean.Option.get (← getOptions) specimen.cycleFixpoint
        for round in [:rounds] do
          let keys := (← (memoCycleLow.get : IO _)).toList.map (·.1) ++ (← (memoCycleRoots.get : IO _)).toList
          if keys.isEmpty then break
          (memoCycleLow.set {} : IO Unit)
          (memoCycleRoots.set {} : IO Unit)
          let before ← memo.get
          let fp (e : Option MemoEntry) : String := match e with
            | some (.done s) => toString (s.ctorStats.map fun (n, _, _, sc) => (n, sc.reprFn sc.val))
            | _ => "-"
          let mut changed : Array SpecKey := #[]
          for k in keys do
            memo.modify (·.erase k)
            let _ ← liftTermElabM <| deriveBestInductiveSchedule k memo
            if fp before[k]? != fp (← memo.get)[k]? then changed := changed.push k
          logInfo m!"specimen.cycleFixpoint: round {round + 1}: {keys.length} re-derived, \
            {changed.size} changed{if changed.isEmpty then "" else s!": {changed.toList.map fun k => s!"{k.inductiveName}{k.outputIndices}"}"}"
          if changed.isEmpty then break
        let tFix0 ← IO.monoMsNow
        let roots := specMeta.toList.map fun (indName, outIdxs, _, ds) =>
          { inductiveName := indName, outputIndices := outIdxs, deriveSort := ds : SpecKey }
        settleModes memo roots
        (Specimen.totalInstanceCache.set none : IO Unit)
        let tSearch ← IO.monoMsNow
        if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
          logInfo m!"⏱ finiteness fixpoint (ms): {tSearch - tFix0}, search before it {tFix0 - tStart}"
        -- DFS from roots to find actually-used deps
        let finalMemo ← memo.get
        let mut usedKeys : Std.HashSet SpecKey := {}
        for (indName, outIdxs, _, ds) in specMeta do
          let key : SpecKey := { inductiveName := indName, outputIndices := outIdxs, deriveSort := ds }
          usedKeys := collectUsedDeps key finalMemo usedKeys
        if Lean.Option.get (← getOptions) specimen.reportRejections then
          let mut lines : Array String := #[]
          let mut rules : Nat := 0
          for key in usedKeys.toList do
            unless key.deriveSort == .Generator || key.deriveSort == .Enumerator do continue
            let some (.done s) := finalMemo[key]? | continue
            if s.alreadyExists then continue
            for (ctor, (steps, _)) in s.baseSchedules ++ s.recSchedules do
              rules := rules + 1
              let pts ← liftTermElabM <| Specimen.Rejections.rejectionPoints steps
              for pt in pts do
                lines := lines.push s!"{key.inductiveName.getString!}{key.outputIndices} {repr key.deriveSort} {ctor.getString!}: {pt}"
          let sorted := lines.qsort (· < ·)
          for l in sorted do timerLog s!"  REJECT {l}"
          logInfo m!"rejection points: {sorted.size} in {rules} rules\n{"\n".intercalate sorted.toList}"
        -- Add all used deps to specMeta (so they're included in the mutual block)
        for key in usedKeys.toList do
          let inBlock := specMeta.any fun (sIndName, sOutIdxs, _, sDs) =>
            sIndName == key.inductiveName && sOutIdxs == key.outputIndices && sDs == key.deriveSort
          if !inBlock then
            let globalName := specimenWorkerName key.inductiveName key.outputIndices key.deriveSort
              (← getCurrNamespace) (← getMainModule)
            specMeta := specMeta.push (key.inductiveName, key.outputIndices, globalName, key.deriveSort)
        -- Use SCC-based compilation from memo
        -- Step 3: SCC decomposition and compilation
        let components := computeSpecSCC usedKeys.toList finalMemo
        let tSCC ← IO.monoMsNow
        -- Print dependency graph + emission order as rich HTML
        let getNumArgs (k : SpecKey) : CommandElabM Nat := liftTermElabM do
          try pure ((← getComponentsOfArrowType (← getConstInfoInduct k.inductiveName).type).size - 1)
          catch _ => pure k.outputIndices.length
        let mut totalEdges : Nat := 0
        for k in usedKeys.toList do
          match finalMemo[k]? with
          | some (.done indSched) =>
            let allScheds := indSched.baseSchedules ++ indSched.recSchedules
            let deps := allScheds.flatMap (fun (_, (steps, _)) => collectNonRecDeps steps)
            let relDeps := deps.filter (fun d => d.kind == .relation || d.kind == .checker)
            let depKeys := relDeps.map (fun d => SpecKey.mk d.inductiveName d.outputIndices d.deriveSort [])
              |>.filter (usedKeys.contains ·) |>.eraseDups
            totalEdges := totalEdges + depKeys.length
          | _ => pure ()
        -- Propagate constraints and compile all specs (before HTML so generated code can be shown)
        let constraintMap ← liftTermElabM <| propagateConstraints components finalMemo
        -- Compute type param indices per spec and detect instance-param constraints (for display)
        let mut typeParamIdxMap : Std.HashMap SpecKey (Array Nat) := {}
        let classesOf (cs : ParamConstraints) : Array Name :=
          cs.foldl (fun acc (c, _) => if acc.contains c then acc else acc.push c) #[]
        let mut displayConstraintMap : Std.HashMap SpecKey (Array Name) :=
          constraintMap.fold (fun m k cs => m.insert k (classesOf cs)) {}
        for (key, _) in constraintMap.toList do
          let (idxs, extraCs) ← liftTermElabM do
            try
              let indInfo ← getConstInfoInduct key.inductiveName
              let argTypes ← getComponentsOfArrowType indInfo.type
              let argTypes := argTypes.pop
              let mut sortIdxs : Array Nat := #[]
              let mut instConstraints : Array Name := #[]
              for i in [:argTypes.size] do
                let ty := argTypes[i]!
                if ty.isSort then
                  sortIdxs := sortIdxs.push i
                else
                  -- Check if this param's type is a typeclass applied to a type param
                  let fn := ty.getAppFn
                  if fn.isConst then
                    if let some tcName := fn.constName? then
                      if (← Meta.isClass? ty).isSome then
                        if !instConstraints.contains tcName then
                          instConstraints := instConstraints.push tcName
              pure (sortIdxs, instConstraints)
            catch _ => pure (#[], #[])
          typeParamIdxMap := typeParamIdxMap.insert key idxs
          if !extraCs.isEmpty then
            let existing := displayConstraintMap[key]?.getD #[]
            let merged := existing ++ extraCs.filter (!existing.contains ·)
            displayConstraintMap := displayConstraintMap.insert key merged
        -- Warn about required constraints that Specimen cannot provide
        let providedConstraints : Std.HashSet Name := Std.HashSet.ofList
          ([``Plausible.Arbitrary, ``Enum, ``DecidableEq] ++
            -- Under Basalt a type parameter's binder is `Basalt.ArbitrarySized`, which the caller supplies.
            (if Lean.Option.get (← getOptions) specimen.emitBasalt then [Name.mkStr2 "Basalt" "ArbitrarySized"]
             else []))
        for (key, cs) in constraintMap.toList do
          let cs := classesOf cs
          if cs.isEmpty then continue
          let numArgs ← liftTermElabM do
            try pure ((← getComponentsOfArrowType (← getConstInfoInduct key.inductiveName).type).size - 1)
            catch _ => pure key.outputIndices.length
          let missing := cs.filter (fun c => !providedConstraints.contains c)
          if !missing.isEmpty then
            let missingStrs : Array String := missing.map Name.getString!
            let providedStrs : Array String := cs.filter providedConstraints.contains |>.map Name.getString!
            logWarning m!"derive_mutual: {key.prettyPrint numArgs} requires [{String.intercalate ", " (cs.map Name.getString!).toList}] but Specimen can only provide [{String.intercalate ", " providedStrs.toList}]. Missing: [{String.intercalate ", " missingStrs.toList}]"
        -- Check for missing concrete instances (e.g. Enum Nat, DecOpt (Foo 1 2))
        for key in usedKeys.toList do
          match finalMemo[key]? with
          | some (.done indSched) =>
            if indSched.alreadyExists then continue
            let allScheds := indSched.baseSchedules ++ indSched.recSchedules
            let allSteps := allScheds.flatMap (fun (_, (steps, _)) => steps)
            let indArgNames := indSched.argNames
            let tpArgNames : Std.HashSet Name := Std.HashSet.ofArray (typeParamIdxMap[key]?.getD #[] |>.filterMap fun i =>
              indArgNames[i]?)
            for step in allSteps do
              match step with
              | .Unconstrained _ (.NonRec (indName, args)) ps =>
                -- Skip if involves type params or is being derived in this call
                let hasTP := args.any fun a => match a with
                  | .Unknown n => tpArgNames.contains n
                  | _ => false
                let isInternal := usedKeys.toList.any (·.inductiveName == indName)
                if !hasTP && !isInternal then
                  -- Under Basalt, the classes the emitted code draws unconstrained values through.
                  -- A checker is compiled off the Basalt path and draws through `Enum`, as its
                  -- binders say (`computeSpecConstraints`).
                  let basalt := Lean.Option.get (← getOptions) specimen.emitBasalt
                    && key.deriveSort != .Checker
                  let tcName := match basalt, ps with
                    | true, _ => Name.mkStr2 "Basalt" "ArbitrarySized"
                    | false, .Generator => ``Plausible.Arbitrary
                    | false, .Enumerator => ``Enum
                  -- The type is checked as written, arguments included: with its arguments left as
                  -- metavariables, a parametrized type's instance (`Enum (List α)`, which needs `Enum α`)
                  -- cannot resolve, and the check reported instances that exist. If the type does not
                  -- elaborate here, the emitted code reports a missing instance itself.
                  let instExists ← liftTermElabM <| Meta.withNewMCtxDepth do
                    try
                      let tyStx ← constructorExprToTSyntaxTerm (.TyCtor indName args)
                      let ty ← Term.withoutErrToSorry (Term.elabType tyStx)
                      let instTy ← mkAppM tcName #[ty]
                      return (← Meta.synthInstance? instTy).isSome
                    catch _ => pure true
                  if !instExists then
                    let numArgs ← liftTermElabM do
                      try pure ((← getComponentsOfArrowType (← getConstInfoInduct key.inductiveName).type).size - 1)
                      catch _ => pure key.outputIndices.length
                    let argsStr := String.intercalate " " (args.map ppConstructorExpr)
                    let typeStr := if args.isEmpty then s!"{indName}" else s!"{indName} {argsStr}"
                    logWarning m!"derive_mutual: {key.prettyPrint numArgs} needs [{tcName.getString!} ({typeStr})] but no such instance exists"
              | .Check (.NonRec (indName, args)) _ =>
                let hasTP := args.any fun a => match a with
                  | .Unknown n => tpArgNames.contains n
                  | _ => false
                let isInternal := usedKeys.toList.any (·.inductiveName == indName)
                if !hasTP && !isInternal then
                  -- Check if DecOpt instance exists for this concrete relation
                  let instExists ← liftTermElabM <| Meta.withNewMCtxDepth do
                    try
                      let depInfo ← getConstInfoInduct indName
                      let indLevels ← depInfo.levelParams.mapM (fun _ => do
                        let lv ← Meta.mkFreshLevelMVar; pure (.succ lv))
                      let numArgs := (← getComponentsOfArrowType depInfo.type).size - 1
                      let mut ty := Lean.mkConst indName indLevels
                      for _ in [:numArgs] do
                        let argTy := (← inferType ty).bindingDomain!
                        let mvar ← Meta.mkFreshExprMVar argTy
                        ty := .app ty mvar
                      let instTy ← mkAppM ``DecOpt #[ty]
                      return (← Meta.synthInstance? instTy).isSome
                    catch _ => pure true
                  if !instExists then
                    let numArgs ← liftTermElabM do
                      try pure ((← getComponentsOfArrowType (← getConstInfoInduct key.inductiveName).type).size - 1)
                      catch _ => pure key.outputIndices.length
                    let argsStr := String.intercalate " " (args.map ppConstructorExpr)
                    let typeStr := if args.isEmpty then s!"{indName}" else s!"{indName} {argsStr}"
                    logWarning m!"derive_mutual: {key.prettyPrint numArgs} needs [DecOpt ({typeStr})] but no such instance exists"
              | .SuchThat _ (.NonRec (indName, args)) ps =>
                let hasTP := args.any fun a => match a with
                  | .Unknown n => tpArgNames.contains n
                  | _ => false
                let isInternal := usedKeys.toList.any (·.inductiveName == indName)
                if !hasTP && !isInternal then
                  let tcName := match ps with
                    | .Generator => ``ArbitrarySizedSuchThat
                    | .Enumerator => ``EnumSizedSuchThat
                  let instExists ← liftTermElabM <| Meta.withNewMCtxDepth do
                    try
                      let depInfo ← getConstInfoInduct indName
                      let indLevels ← depInfo.levelParams.mapM (fun _ => do
                        let lv ← Meta.mkFreshLevelMVar; pure (.succ lv))
                      let numArgs := (← getComponentsOfArrowType depInfo.type).size - 1
                      let mut ty := Lean.mkConst indName indLevels
                      for _ in [:numArgs] do
                        let argTy := (← inferType ty).bindingDomain!
                        let mvar ← Meta.mkFreshExprMVar argTy
                        ty := .app ty mvar
                      -- Try synthesizing as a simple application (for concrete types)
                      let instTy ← mkAppM tcName #[ty, ← Meta.mkFreshExprMVar none]
                      return (← Meta.synthInstance? instTy).isSome
                    catch _ => pure true
                  if !instExists then
                    let sortStr := match ps with | .Generator => "ArbitrarySizedSuchThat" | .Enumerator => "EnumSizedSuchThat"
                    let numArgs ← liftTermElabM do
                      try pure ((← getComponentsOfArrowType (← getConstInfoInduct key.inductiveName).type).size - 1)
                      catch _ => pure key.outputIndices.length
                    let argsStr := String.intercalate " " (args.map ppConstructorExpr)
                    let typeStr := if args.isEmpty then s!"{indName}" else s!"{indName} {argsStr}"
                    logWarning m!"derive_mutual: {key.prettyPrint numArgs} needs [{sortStr} ({typeStr})] but no such instance exists"
              | _ => pure ()
          | _ => pure ()
        -- `specimen.silent` suppresses all informational output below.
        let silent ← inSilentMode
        let tPreCodegen ← IO.monoMsNow
        -- The pretty-printed code map is only consumed by the rich widget; skip it otherwise.
        let richOutput := Lean.Option.get (← getOptions) specimen.richOutput
        let (compiledComponents, compiledCodeMap) ←
          compileSpecComponents components finalMemo constraintMap (buildCodeMap := richOutput) attrKind
        let tCodegen ← IO.monoMsNow
        -- Build HTML output using ProofWidgets (controlled by specimen.richOutput)
        let mkSpan (style : Json) (text : String) : ProofWidgets.Html :=
          .element "span" #[("style", style)] #[.text text]
        let headerStyle := json% {"fontWeight": "bold", "fontSize": "1.2em", "color": "#4fc1ff"}
        let srcStyle := json% {"color": "#dcdcaa", "fontWeight": "bold"}
        let dstStyle := json% {"color": "#9cdcfe"}
        let reqStyle := json% {"color": "#c586c0", "fontStyle": "italic"}
        let schedStyle := json% {"color": "#ce9178", "fontSize": "0.9em", "whiteSpace": "pre", "fontFamily": "var(--vscode-editor-font-family, monospace)"}
        let singletonStyle := json% {"color": "#b5cea8"}
        let mutualStyle := json% {"color": "#ce9178", "fontWeight": "bold"}
        let scoreStyle := json% {"color": "#808080", "fontSize": "0.9em"}
        let mut htmlChildren : Array ProofWidgets.Html := #[]
        -- Title
        htmlChildren := htmlChildren.push (.element "div" #[("style", json% {"marginBottom": "12px"})] #[
          mkSpan headerStyle s!"⚙ derive_mutual — {usedKeys.size} specs, {components.length} components"
        ])
        -- Merged emission order + constructor schedules (topological)
        let bundle ← liftTermElabM Scoring.getActiveScorerBundle
        -- Score color: green (good) → red (bad) via bundle.scoreBadness ∈ [0,1]
        let scoreToColor (score : Score) : String :=
          let b := bundle.scoreBadness score
          let hue := (1.0 - b) * 120.0
          s!"hsl({Float.toString hue}, 70%, 60%)"
        -- Aggregate spec-level color from the inductive-level score
        let specColor (indSched : InductiveSchedule) : String :=
          scoreToColor indSched.score
        let mkCtorItems (indSched : InductiveSchedule) : Array ProofWidgets.Html := Id.run do
          let allScheds := indSched.baseSchedules ++ indSched.recSchedules
          let mut items : Array ProofWidgets.Html := #[]
          for (ctorName, schedule@(steps, _)) in allScheds do
            let isBase := indSched.baseSchedules.any (fun (n, _) => n == ctorName)
            let tag := if isBase then "base" else "rec"
            let tagColor := if isBase then json% {"color": "#4ec9b0"} else json% {"color": "#d7ba7d"}
            let (ctorInfoStr, ctorColor) := match indSched.ctorStats.find? (fun (n, _, _, _) => n == ctorName) with
              | some (_, us, count, score) =>
                let timeStr := if us >= 1000 then s!"{us / 1000}ms" else if us > 0 then s!"{us}μs" else ""
                let countStr := if count > 1 then s!"{count} considered" else ""
                let scoreStr := bundle.reprScore score
                let parts := [timeStr, countStr, scoreStr].filter (· != "")
                (s!" ({String.intercalate ", " parts})", scoreToColor score)
              | none => ("", scoreToColor bundle.emptyScore)
            let ctorNameStyle := json% {"color": $(ctorColor), "fontWeight": "bold"}
            items := items.push (ProofWidgets.Html.element "details" #[] #[
              .element "summary" #[("style", json% {"cursor": "pointer", "marginBottom": "2px"})] #[
                mkSpan ctorNameStyle ctorName.getString!,
                .text " ",
                mkSpan tagColor s!"[{tag}]",
                mkSpan scoreStyle ctorInfoStr
              ],
              .element "div" #[("style", json% {"marginLeft": "16px", "marginBottom": "6px", "padding": "4px 8px", "background": "#1a1a2e", "borderRadius": "4px", "border": "1px solid #2a2a4a", "whiteSpace": "pre", "fontFamily": "var(--vscode-editor-font-family, monospace)", "fontSize": "0.9em", "lineHeight": "1.5"})]
                (let stepHtmls := steps.toArray.map fun step =>
                  let stepStr := ppStep step
                  let color := match step with
                    | .Check _ false => "hsl(0, 70%, 60%)"
                    | .Check (.NonRec (name, _)) true =>
                      let depKey := SpecKey.mk name [] .Checker []
                      match finalMemo[depKey]? with
                      | some (.done depSched) => specColor depSched
                      | _ => "hsl(30, 70%, 60%)"
                    | .Check _ true => "hsl(30, 70%, 60%)"
                    | .Unconstrained _ (.NonRec (name, _)) _ =>
                      let depKey := SpecKey.mk name [] .Generator []
                      match finalMemo[depKey]? with
                      | some (.done depSched) => specColor depSched
                      | _ => "hsl(60, 70%, 60%)"
                    | .Unconstrained _ _ _ => "hsl(60, 70%, 60%)"
                    | .SuchThat vs (.NonRec (name, args)) ps =>
                      let outNames := vs.map Prod.fst
                      let outIdxs := computeOutputIndices args outNames
                      let ds := match ps with | .Generator => DeriveSort.Generator | .Enumerator => .Enumerator
                      let depKey := SpecKey.mk name outIdxs ds []
                      match finalMemo[depKey]? with
                      | some (.done depSched) => specColor depSched
                      | _ => "hsl(90, 70%, 60%)"
                    | .SuchThat _ (.Rec ..) _ => "hsl(200, 50%, 60%)"
                    | .SuchThat _ (.MutRec ..) _ => "hsl(200, 50%, 60%)"
                    | .Match .. => "hsl(120, 40%, 60%)"
                  ProofWidgets.Html.element "div" #[] #[mkSpan (json% {"color": $(color)}) stepStr]
                let (_, sort) := schedule
                let conclusionStr := match sort with
                  | .ProducerSchedule _ conclusion =>
                    let outputStr := match conclusion with
                      | [e] => ppConstructorExpr e
                      | es => s!"({String.intercalate ", " (es.map ppConstructorExpr)})"
                    s!"return {outputStr}"
                  | .CheckerSchedule => "return ok"
                  | .TheoremSchedule hyp _ => s!"check_conclusion {ppHypothesisExpr hyp}"
                let conclusionHtml := ProofWidgets.Html.element "div" #[] #[mkSpan (json% {"color": "hsl(120, 70%, 70%)"}) conclusionStr]
                stepHtmls.push conclusionHtml)
            ])
          items
        let mut orderItems : Array ProofWidgets.Html := #[]
        for comp in components do
          if comp.length > 1 then
            let mut mutualItems : Array ProofWidgets.Html := #[]
            for k in comp do
              let numArgs ← getNumArgs k
              match finalMemo[k]? with
              | some (.done indSched) =>
                let timeStr := if indSched.derivationTimeUs >= 1000 then s!" {indSched.derivationTimeUs / 1000}ms"
                  else if indSched.derivationTimeUs > 0 then s!" {indSched.derivationTimeUs}μs" else ""
                let nCtors := indSched.baseSchedules.length + indSched.recSchedules.length
                let ctorItems := mkCtorItems indSched
                let specNameStyle := json% {"color": $(specColor indSched), "fontWeight": "bold"}
                let indScoreStr := bundle.reprScore indSched.score
                let codeDropdown : Array ProofWidgets.Html := match compiledCodeMap[k]? with
                  | some (defStr, instStr) =>
                    let codeStyle := json% {"whiteSpace": "pre-wrap", "fontFamily": "var(--vscode-editor-font-family, monospace)", "fontSize": "0.85em", "lineHeight": "1.4", "padding": "8px", "background": "#0d1117", "borderRadius": "4px", "border": "1px solid #30363d", "overflow": "auto", "maxHeight": "400px"}
                    #[ProofWidgets.Html.element "details" #[] #[
                      .element "summary" #[("style", json% {"cursor": "pointer", "marginTop": "4px", "marginBottom": "2px"})] #[
                        mkSpan (json% {"color": "#79c0ff", "fontSize": "0.9em"}) "📝 generated code"
                      ],
                      .element "div" #[("style", codeStyle)] #[.text (defStr ++ "\n\n" ++ instStr)]
                    ]]
                  | none => #[]
                let cs := displayConstraintMap[k]?.getD #[]
                let tpIdxs := typeParamIdxMap[k]?.getD #[]
                mutualItems := mutualItems.push (ProofWidgets.Html.element "details" #[] #[
                  .element "summary" #[("style", json% {"cursor": "pointer", "marginBottom": "2px"})] #[
                    mkSpan specNameStyle (k.prettyPrint numArgs cs tpIdxs),
                    mkSpan scoreStyle s!" ({nCtors} ctors{timeStr}) score: {indScoreStr}"
                  ],
                  .element "div" #[("style", json% {"marginLeft": "12px"})] (ctorItems ++ codeDropdown)
                ])
              | _ => pure ()
            orderItems := orderItems.push (.element "div" #[("style", json% {"marginBottom": "6px", "paddingLeft": "4px", "borderLeft": "3px solid #ce9178"})] (#[
              mkSpan mutualStyle s!"◆ mutual ({comp.length}):",
              .element "br" #[] #[]
            ] ++ mutualItems))
          else
            let k := comp.head!
            let numArgs ← getNumArgs k
            match finalMemo[k]? with
            | some (.done indSched) =>
              if indSched.alreadyExists then
                orderItems := orderItems.push (.element "div" #[("style", json% {"marginBottom": "2px"})] #[
                  .text "● ", mkSpan singletonStyle (k.prettyPrint numArgs),
                  mkSpan scoreStyle " (pre-existing)"
                ])
              else
                let timeStr := if indSched.derivationTimeUs >= 1000 then s!" {indSched.derivationTimeUs / 1000}ms"
                  else if indSched.derivationTimeUs > 0 then s!" {indSched.derivationTimeUs}μs" else ""
                let nCtors := indSched.baseSchedules.length + indSched.recSchedules.length
                let ctorItems := mkCtorItems indSched
                let specNameStyle := json% {"color": $(specColor indSched), "fontWeight": "bold"}
                let indScoreStr := bundle.reprScore indSched.score
                let codeDropdown : Array ProofWidgets.Html := match compiledCodeMap[k]? with
                  | some (defStr, instStr) =>
                    let codeStyle := json% {"whiteSpace": "pre-wrap", "fontFamily": "var(--vscode-editor-font-family, monospace)", "fontSize": "0.85em", "lineHeight": "1.4", "padding": "8px", "background": "#0d1117", "borderRadius": "4px", "border": "1px solid #30363d", "overflow": "auto", "maxHeight": "400px"}
                    #[ProofWidgets.Html.element "details" #[] #[
                      .element "summary" #[("style", json% {"cursor": "pointer", "marginTop": "4px", "marginBottom": "2px"})] #[
                        mkSpan (json% {"color": "#79c0ff", "fontSize": "0.9em"}) "📝 generated code"
                      ],
                      .element "div" #[("style", codeStyle)] #[.text (defStr ++ "\n\n" ++ instStr)]
                    ]]
                  | none => #[]
                let cs := displayConstraintMap[k]?.getD #[]
                let tpIdxs := typeParamIdxMap[k]?.getD #[]
                orderItems := orderItems.push (ProofWidgets.Html.element "details" #[] #[
                  .element "summary" #[("style", json% {"cursor": "pointer", "marginBottom": "2px"})] #[
                    .text "● ",
                    mkSpan specNameStyle (k.prettyPrint numArgs cs tpIdxs),
                    mkSpan scoreStyle s!" ({nCtors} ctors{timeStr}) score: {indScoreStr}"
                  ],
                  .element "div" #[("style", json% {"marginLeft": "12px"})] (ctorItems ++ codeDropdown)
                ])
            | _ => pure ()
        htmlChildren := htmlChildren.push (ProofWidgets.Html.element "details" #[("open", json% true)] #[
          .element "summary" #[("style", json% {"cursor": "pointer", "fontWeight": "bold", "color": "#569cd6", "marginBottom": "6px"})] #[
            .text "📋 Derived Specs (topological order)"
          ],
          .element "div" #[("style", json% {"marginLeft": "8px"})] orderItems
        ])
        -- Dependency graph with clickable constructors showing schedules
        if totalEdges > 0 then
          let getCtorSchedule (specKey : SpecKey) (ctorName : String) : String :=
            match finalMemo[specKey]? with
            | some (.done indSched) =>
              let allScheds := indSched.baseSchedules ++ indSched.recSchedules
              match allScheds.find? (fun (n, _) => n.getString! == ctorName) with
              | some (_, schedule) => ppSchedule schedule
              | none => "(schedule not found)"
            | _ => "(not derived)"
          -- Build graph section
          let mut graphItems : Array ProofWidgets.Html := #[]
          for k in usedKeys.toList do
            let nArgs ← getNumArgs k
            let label := k.prettyPrint nArgs
            match finalMemo[k]? with
            | some (.done indSched) =>
              let allScheds := indSched.baseSchedules ++ indSched.recSchedules
              let mut depCtors : Std.HashMap SpecKey (List Name) := {}
              for (ctorName, (steps, _)) in allScheds do
                let deps := collectNonRecDeps steps
                let relDeps := deps.filter (fun d => d.kind == .relation || d.kind == .checker)
                for d in relDeps do
                  let dk := SpecKey.mk d.inductiveName d.outputIndices d.deriveSort []
                  if usedKeys.contains dk then
                    let existing := depCtors.getD dk []
                    if ctorName ∉ existing then
                      depCtors := depCtors.insert dk (existing ++ [ctorName])
              if !depCtors.isEmpty then
                let mut dstItems : Array ProofWidgets.Html := #[]
                for (dk, ctors) in depCtors.toList do
                  let dkArgs ← getNumArgs dk
                  -- Each constructor is a clickable details showing its schedule
                  let ctorElements ← ctors.toArray.mapM fun ctorName => do
                    let schedText := getCtorSchedule k ctorName.getString!
                    pure (ProofWidgets.Html.element "details" #[("style", json% {"display": "inline"})] #[
                      .element "summary" #[("style", json% {"cursor": "pointer", "display": "inline", "color": "#4ec9b0"})] #[
                        .text ctorName.getString!
                      ],
                      .element "div" #[("style", json% {"marginLeft": "24px", "marginBottom": "4px", "padding": "4px 8px", "background": "#1e1e1e", "borderRadius": "4px", "border": "1px solid #3c3c3c"})] #[
                        mkSpan schedStyle schedText
                      ]
                    ])
                  let ctorSep := ctorElements.foldl (init := (#[] : Array ProofWidgets.Html)) fun acc el =>
                    if acc.isEmpty then #[el] else acc ++ #[.text ", ", el]
                  dstItems := dstItems.push (.element "div" #[("style", json% {"marginLeft": "16px", "marginBottom": "3px"})] #[
                    mkSpan reqStyle "requires ",
                    mkSpan dstStyle (dk.prettyPrint dkArgs),
                    .text "  via ",
                    .element "span" #[] ctorSep
                  ])
                graphItems := graphItems.push (.element "details" #[] #[
                  .element "summary" #[("style", json% {"cursor": "pointer", "marginBottom": "2px"})] #[
                    mkSpan srcStyle label,
                    mkSpan (json% {"color": "#808080"}) s!" ({depCtors.size} deps)"
                  ],
                  .element "div" #[] dstItems
                ])
            | _ => pure ()
          htmlChildren := htmlChildren.push (ProofWidgets.Html.element "details" #[] #[
            .element "summary" #[("style", json% {"cursor": "pointer", "fontWeight": "bold", "color": "#569cd6", "marginTop": "12px", "marginBottom": "6px"})] #[
              .text s!"📊 Dependency Graph ({totalEdges} edges)"
            ],
            .element "div" #[("style", json% {"marginLeft": "8px", "borderLeft": "2px solid #3c3c3c", "paddingLeft": "12px"})] graphItems
          ])
        -- Pattern coverage trie: for each derived inductive, show the leaves of its
        -- input-space trie. Each leaf is a maximally-refined input pattern annotated
        -- with which constructors cover it and their schedule scores. Leaves with no
        -- covering constructor are unsupported inputs; leaves covered only by expensive
        -- constructors highlight where generation quality is weakest.
        let mut trieItems : Array ProofWidgets.Html := #[]
        for k in usedKeys.toList do
          match finalMemo[k]? with
          | some (.done indSched) =>
            if indSched.alreadyExists then pure ()
            else
              let nArgs ← getNumArgs k
              let leaves ← liftTermElabM do
                let indInfo ← getConstInfoInduct k.inductiveName
                let mut patterns : List (Name × PatternCoverage.CovPattern) := []
                for ctorName in indInfo.ctors do
                  let ctorInfo ← getConstInfoCtor ctorName
                  let pat ← forallTelescopeReducing ctorInfo.type fun _ conclusion => do
                    PatternCoverage.conclusionToCovPattern k.inductiveName conclusion k.outputIndices indInfo.numParams
                  patterns := patterns ++ [(ctorName, pat)]
                let numAllArgs := indInfo.numParams + indInfo.numIndices
                let initChildren := (List.range numAllArgs).map fun i =>
                  if i ∈ k.outputIndices then PatternCoverage.CovPattern.output else .wild
                let initPat := PatternCoverage.CovPattern.ctr k.inductiveName initChildren
                let tree ← PatternCoverage.coverPatterns patterns initPat
                return PatternCoverage.collectLeaves tree
              let ctorScores : List (Name × Score) := indSched.ctorStats.map fun (name, _, _, score) => (name, score)
              let mut leafHtmls : Array ProofWidgets.Html := #[]
              for (pat, rules) in leaves do
                let covering : List (Name × Score) := rules.filterMap fun r =>
                  ctorScores.find? (fun x => x.1 == r)
                let leafScore := bundle.leafAggregator covering
                let patStr := PatternCoverage.ppCovPattern pat
                let leafColor := scoreToColor leafScore
                if covering.isEmpty then
                  leafHtmls := leafHtmls.push (.element "div" #[("style", json% {"marginLeft": "8px", "marginBottom": "4px"})] #[
                    mkSpan (json% {"color": "hsl(0, 70%, 60%)"}) s!"{patStr}",
                    .element "br" #[] #[],
                    mkSpan (json% {"color": "hsl(0, 50%, 50%)", "marginLeft": "16px"}) "UNCOVERED"
                  ])
                else
                  let ctorItems : Array ProofWidgets.Html := covering.toArray.map fun (r, s) =>
                    let shortName := (r.componentsRev.head?.getD r).toString
                    let ctorColor := scoreToColor s
                    ProofWidgets.Html.element "div" #[("style", json% {"marginLeft": "16px"})] #[
                      mkSpan (json% {"color": $(ctorColor)}) s!"{shortName}: {bundle.reprScore s}"
                    ]
                  let aggregateHtml := ProofWidgets.Html.element "div" #[("style", json% {"marginLeft": "16px", "fontStyle": "italic"})] #[
                    mkSpan (json% {"color": $(leafColor)}) s!"aggregates to: {bundle.reprScore leafScore}"
                  ]
                  leafHtmls := leafHtmls.push (.element "div" #[("style", json% {"marginLeft": "8px", "marginBottom": "6px"})] (
                    #[mkSpan (json% {"color": $(leafColor), "fontWeight": "bold"}) patStr] ++
                    ctorItems ++
                    #[aggregateHtml]
                  ))
              let indScoreStr := bundle.reprScore indSched.score
              trieItems := trieItems.push (ProofWidgets.Html.element "details" #[] #[
                .element "summary" #[("style", json% {"cursor": "pointer", "marginBottom": "2px"})] #[
                  mkSpan (json% {"color": $(specColor indSched), "fontWeight": "bold"}) (k.prettyPrint nArgs),
                  mkSpan scoreStyle s!" ({leaves.length} leaves, score: {indScoreStr})"
                ],
                .element "div" #[("style", json% {"marginLeft": "12px", "padding": "4px 0", "fontSize": "0.9em", "fontFamily": "var(--vscode-editor-font-family, monospace)"})] leafHtmls
              ])
          | _ => pure ()
        if !trieItems.isEmpty then
          htmlChildren := htmlChildren.push (ProofWidgets.Html.element "details" #[] #[
            .element "summary" #[("style", json% {"cursor": "pointer", "fontWeight": "bold", "color": "#569cd6", "marginTop": "12px", "marginBottom": "6px"})] #[
              .text s!"🌲 Pattern Coverage ({trieItems.size} inductives)"
            ],
            .element "div" #[("style", json% {"marginLeft": "8px", "borderLeft": "2px solid #3c3c3c", "paddingLeft": "12px"})] trieItems
          ])
        -- Emit the full HTML widget (at top of infoview)
        if richOutput && !silent then
          let fullHtml := ProofWidgets.Html.element "div" #[("style", json% {"fontFamily": "var(--vscode-editor-font-family, monospace)", "fontSize": "13px", "lineHeight": "1.6", "padding": "8px"})] htmlChildren
          let graphMsg ← liftCoreM <| Lean.MessageData.ofHtml fullHtml
            s!"derive_mutual: {usedKeys.size} specs in {components.length} components"
          logInfo graphMsg
        -- Plain-text fallback output (accessible to LLMs and non-IDE tooling)
        -- Levels: 0=off, 1=names+quality, 2=full schedules for poor-quality, 3=everything
        let textLevel := Lean.Option.get (← getOptions) specimen.textOutput
        if textLevel > 0 && !silent then
          let specQuality (indSched : InductiveSchedule) : String :=
            let b := bundle.scoreBadness indSched.score
            if b ≤ 0.2 then "★★★"
            else if b ≤ 0.5 then "★★☆"
            else if b ≤ 0.8 then "★☆☆"
            else "☆☆☆"
          let showSchedules (indSched : InductiveSchedule) : Bool :=
            textLevel ≥ 3 || (textLevel ≥ 2 && bundle.scoreBadness indSched.score > 0.5)
          let mut lines : Array String := #[]
          lines := lines.push s!"⚙ derive_mutual — {usedKeys.size} specs, {components.length} components"
          lines := lines.push ""
          lines := lines.push "── Derived Specs (topological order) ──"
          for comp in components do
            if comp.length > 1 then
              lines := lines.push s!"  ◆ mutual ({comp.length}):"
              for k in comp do
                let numArgs ← getNumArgs k
                match finalMemo[k]? with
                | some (.done indSched) =>
                  let nCtors := indSched.baseSchedules.length + indSched.recSchedules.length
                  let cs := displayConstraintMap[k]?.getD #[]
                  let tpIdxs := typeParamIdxMap[k]?.getD #[]
                  lines := lines.push s!"    {specQuality indSched} {k.prettyPrint numArgs cs tpIdxs} ({nCtors} ctors) [{bundle.reprScore indSched.score}]"
                  if showSchedules indSched then
                    let allScheds := indSched.baseSchedules ++ indSched.recSchedules
                    for (ctorName, schedule) in allScheds do
                      let isBase := indSched.baseSchedules.any (fun (n, _) => n == ctorName)
                      let tag := if isBase then "base" else "rec"
                      let ctorScore := match indSched.ctorStats.find? (fun (n, _, _, _) => n == ctorName) with
                        | some (_, _, _, s) => bundle.reprScore s
                        | none => "?"
                      lines := lines.push s!"      {ctorName.getString!} [{tag}] {ctorScore}"
                      lines := lines.push s!"        {ppSchedule schedule}"
                | _ => pure ()
            else
              let k := comp.head!
              let numArgs ← getNumArgs k
              match finalMemo[k]? with
              | some (.done indSched) =>
                if indSched.alreadyExists then
                  lines := lines.push s!"  ● {k.prettyPrint numArgs} (pre-existing)"
                else
                  let nCtors := indSched.baseSchedules.length + indSched.recSchedules.length
                  let cs := displayConstraintMap[k]?.getD #[]
                  let tpIdxs := typeParamIdxMap[k]?.getD #[]
                  lines := lines.push s!"  ● {specQuality indSched} {k.prettyPrint numArgs cs tpIdxs} ({nCtors} ctors) [{bundle.reprScore indSched.score}]"
                  if showSchedules indSched then
                    let allScheds := indSched.baseSchedules ++ indSched.recSchedules
                    for (ctorName, schedule) in allScheds do
                      let isBase := indSched.baseSchedules.any (fun (n, _) => n == ctorName)
                      let tag := if isBase then "base" else "rec"
                      let ctorScore := match indSched.ctorStats.find? (fun (n, _, _, _) => n == ctorName) with
                        | some (_, _, _, s) => bundle.reprScore s
                        | none => "?"
                      lines := lines.push s!"      {ctorName.getString!} [{tag}] {ctorScore}"
                      lines := lines.push s!"        {ppSchedule schedule}"
              | _ => pure ()
          if textLevel ≥ 2 && totalEdges > 0 then
            lines := lines.push ""
            lines := lines.push s!"── Dependency Graph ({totalEdges} edges) ──"
            for k in usedKeys.toList do
              let nArgs ← getNumArgs k
              let label := k.prettyPrint nArgs
              match finalMemo[k]? with
              | some (.done indSched) =>
                let allScheds := indSched.baseSchedules ++ indSched.recSchedules
                let mut depCtors : Std.HashMap SpecKey (List Name) := {}
                for (ctorName, (steps, _)) in allScheds do
                  let deps := collectNonRecDeps steps
                  let relDeps := deps.filter (fun d => d.kind == .relation || d.kind == .checker)
                  for d in relDeps do
                    let dk := SpecKey.mk d.inductiveName d.outputIndices d.deriveSort []
                    if usedKeys.contains dk then
                      let existing := depCtors.getD dk []
                      if ctorName ∉ existing then
                        depCtors := depCtors.insert dk (existing ++ [ctorName])
                if !depCtors.isEmpty then
                  lines := lines.push s!"  {label} ({depCtors.size} deps)"
                  for (dk, ctors) in depCtors.toList do
                    let dkArgs ← getNumArgs dk
                    let ctorStrs := ctors.map (fun n => n.getString!)
                    lines := lines.push s!"    requires {dk.prettyPrint dkArgs}  via {String.intercalate ", " ctorStrs}"
              | _ => pure ()
          if textLevel ≥ 3 then
            lines := lines.push ""
            lines := lines.push "── Generated Code ──"
            for (_, defCmds, instCmds) in compiledComponents do
              if defCmds.isEmpty then continue
              let mutualCmd ← if defCmds.size > 1 then
                `(command| mutual $defCmds* end)
              else pure defCmds[0]!
              let mutualStr ← liftTermElabM <| try
                let fmt ← Lean.PrettyPrinter.ppCommand mutualCmd
                pure fmt.pretty
              catch _ => pure "(failed to pretty-print)"
              lines := lines.push mutualStr
              for instCmd in instCmds do
                let instStr ← liftTermElabM <| try
                  let fmt ← Lean.PrettyPrinter.ppCommand instCmd
                  pure fmt.pretty
                catch _ => pure "(failed to pretty-print)"
                lines := lines.push instStr
              lines := lines.push ""
          logInfo m!"{String.intercalate "\n" lines.toList}"
        -- Plain-text emission summary (when the rich widget is off)
        let richOutput := Lean.Option.get (← getOptions) specimen.richOutput
        if !richOutput && !silent then
          for (compMeta, defCmds, _) in compiledComponents do
            if defCmds.isEmpty then continue
            let specDescs ← compMeta.toList.mapM fun (k, _) => do
              let numArgs ← getNumArgs k
              let scoreStr := match finalMemo[k]? with
                | some (.done indSched) =>
                  if indSched.alreadyExists then "(pre-existing)"
                  else s!"({indSched.baseSchedules.length} base, {indSched.recSchedules.length} rec)"
                | _ => ""
              let cs := displayConstraintMap[k]?.getD #[]
              let tpIdxs := typeParamIdxMap[k]?.getD #[]
              pure s!"{k.prettyPrint numArgs cs tpIdxs} {scoreStr}"
            if defCmds.size > 1 then
              logInfo m!"  ◆ mutual ({defCmds.size}):
    {String.intercalate "
    " specDescs}"
            else
              logInfo m!"  ● {specDescs.head!}"
        -- Emit compiled components (mutual blocks + instances) — shared with the tactic
        let tWidget ← IO.monoMsNow
        -- The specs the user wrote come first in `specMeta`; auto-derived dependencies follow them.
        emitSpecComponents compiledComponents attrKind
          ((specMeta.toList.take specEntries.size).map fun (r, os, _, ds) => (r, os, ds))
        let tEmit ← IO.monoMsNow
        if Lean.Option.get (← getOptions) specimen.reportPhaseTimers then
          logInfo m!"⏱ derive_mutual phases (ms): search {tSearch - tStart}, scc {tSCC - tSearch}, constraints+checks {tPreCodegen - tSCC}, codegen+pp {tCodegen - tPreCodegen}, widget+text {tWidget - tCodegen}, emit/elab {tEmit - tWidget}  |  total {tEmit - tStart}"
      else
        -- Fallback: no auto-derive, use old per-entry compilation. It emits no laws, so a law asked for
        -- would go unproved without a word.
        if Lean.Option.get (← getOptions) specimen.emitSound then
          throwError "specimen.emitSound has no effect without specimen.autoDeriveDeps: the derivation \
            without it emits no laws. Set specimen.autoDeriveDeps, or turn specimen.emitSound off."
        if Lean.Option.get (← getOptions) specimen.emitComplete then
          throwError "specimen.emitComplete has no effect without specimen.autoDeriveDeps: the derivation \
            without it emits no laws. Set specimen.autoDeriveDeps, or turn specimen.emitComplete off."
        if ← deriveFloorsRequested then
          throwError "specimen.deriveFloors has no effect without specimen.autoDeriveDeps: the derivation \
            without it derives no floors. Set specimen.autoDeriveDeps, or turn specimen.deriveFloors off."
        let siblings := specMeta.toList
        let mut defCmds : Array (TSyntax `command) := #[]
        let mut instCmds : Array (TSyntax `command) := #[]
        for i in [:specEntries.size] do
          let rawEntry := specEntries[i]!
          -- Extract term from mutualEntry syntax (skip optional keyword)
          let termStx : TSyntax `term := Id.run do
            let children : Array Syntax := rawEntry.getArgs
            if children.size >= 2 then ⟨children[1]!⟩ else ⟨rawEntry⟩
          let (_, _, globalName, _) := specMeta[i]!
          let rewriter := fun steps => rewriteMutualCalls steps siblings
          let (defCmd, instCmd) ← liftTermElabM do
            let e ← elabTerm termStx .none
            withParsedDerivingArgs e fun args outVars outTypes indName indLevels indArgs => do
              let parts ← deriveConstrainedProducerParts args outVars outTypes indName indLevels indArgs .Generator rewriter (some globalName)
              let (baseProducers, inductiveProducers, freshenedOutputNames, freshArgIdents, outputTypes, localCtx, _, inductiveLevels, producerSort) := parts
              mkConstrainedProducerMutualPieces baseProducers inductiveProducers
                indName inductiveLevels freshArgIdents freshenedOutputNames.toList
                outputTypes.toList producerSort localCtx globalName .Generator
          defCmds := defCmds.push defCmd
          instCmds := instCmds.push instCmd
        let mutualCmd ← `(command| mutual $defCmds* end)
        elabCommand mutualCmd
        for (rel, outs, w, sort) in specMeta do
          let w' := (← getCurrNamespace) ++ w
          let w := if (← getEnv).contains w' then w' else w
          let visibility := Specimen.WorkerVisibility.ofAttrKind attrKind (← getCurrNamespace) (← getMainModule)
          modifyEnv (Specimen.specimenWorkerExt.addEntry · (w, { sort, rel, outs, visibility }))
        for instCmd in instCmds do
          elabCommand (setInstanceVisibility instCmd attrKind)
/-! ## The single-relation commands are `derive_mutual`

`derive_generator`, `derive_generator_multi`, `derive_enumerator` and `derive_checker` predate `derive_mutual`,
which derives the same thing with its dependencies (`specimen.autoDeriveDeps`), the Basalt emission and
every other default. They are `derive_mutual` of one entry now, and deprecated. The old elaborators
(`elabDeriveGenerator` and the others) remain as functions, unused by the commands. -/

/-- `derive_generator t` is `derive_mutual generator t`. -/
@[command_elab generator_deriver]
def elabDeriveGeneratorDeprecated : CommandElab := fun stx => do
  match stx with
  | `(derive_generator $descr:term) => do
    if Lean.Option.get (← getOptions) specimen.legacyDeriveCommands then
      return ← elabDeriveGenerator stx
    if Lean.Option.get (← getOptions) specimen.warnDeprecated then
      logWarning "`derive_generator` is deprecated: it is now `derive_mutual generator (…)`, which also derives its dependencies"
    elabCommand (← `(derive_mutual generator $descr))
  | _ => throwUnsupportedSyntax

/-- `derive_generator_multi t` is `derive_mutual generator t` (a generator's outputs are multi-output). -/
@[command_elab generator_multi_deriver]
def elabDeriveGeneratorMultiDeprecated : CommandElab := fun stx => do
  match stx with
  | `(derive_generator_multi $descr:term) => do
    if Lean.Option.get (← getOptions) specimen.legacyDeriveCommands then
      return ← elabDeriveGeneratorMulti stx
    if Lean.Option.get (← getOptions) specimen.warnDeprecated then
      logWarning "`derive_generator_multi` is deprecated: it is now `derive_mutual generator (…)`"
    elabCommand (← `(derive_mutual generator $descr))
  | _ => throwUnsupportedSyntax

/-- `derive_enumerator t` is `derive_mutual enumerator t`. -/
@[command_elab enumerator_deriver]
def elabDeriveEnumeratorDeprecated : CommandElab := fun stx => do
  match stx with
  | `(derive_enumerator $descr:term) => do
    if Lean.Option.get (← getOptions) specimen.legacyDeriveCommands then
      return ← elabDeriveScheduledEnumerator stx
    if Lean.Option.get (← getOptions) specimen.warnDeprecated then
      logWarning "`derive_enumerator` is deprecated: it is now `derive_mutual enumerator (…)`"
    elabCommand (← `(derive_mutual enumerator $descr))
  | _ => throwUnsupportedSyntax
