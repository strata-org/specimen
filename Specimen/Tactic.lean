import Specimen.DeriveConstrainedProducer
import Specimen.DeriveChecker
import Specimen.MExp
import Specimen.Schedules
import Specimen.DeriveSchedules
import Specimen.Debug
import Specimen.Utils
import Specimen.TheoremChecker
import Specimen.LazyList
import Specimen.Tactic.Schedule
import Specimen.Tactic.TestLoop
import Specimen.Tactic.Shrink
import Specimen.Tactic.Widget
import Specimen.Tactic.Walk
import Specimen.Tactic.Steer

import Plausible.Tactic
import Plausible.DeriveShrinkable

import Lean.Elab.Tactic
import Lean.Elab.Command

open Lean Elab Tactic Meta Term Command
open Idents Schedules Plausible Plausible.Decorations MExp

/-! # Property testing for theorem statements

Analogous to QuickChick's `quickchick`. Given a proposition of the form
`∀ x₁ … xₙ, H₁ → … → Hₘ → C`, the statement is treated as a virtual constructor whose
variables are all outputs: the hypotheses become a schedule that generates witnesses
satisfying them, and `C` is checked against each. Transitive dependencies are derived
through the same schedule search as `derive_mutual`.

Two entry points, both accepting an optional size configuration in any order:

```lean
specimen_test (min := 1, max := 8, tests := 200) (∀ n, P n → Q n)   -- command
example : ∀ n, P n → Q n := by specimen                             -- tactic
```

The tactic tests the current goal and leaves it open; a counterexample is reported as an
error naming each variable and its value. Generation size ramps linearly from `min` to
`max` across the run, so the defaults `min := 1`, `max := 100`, `tests := 100` try each
size once.

Shrinking is controlled by `specimen.shrink`, `specimen.shrinkBreadth` and
`specimen.shrinkDepth`; see `Specimen/Debug.lean`.
-/

namespace Specimen.Tactic


syntax minField := &"min" " := " num
syntax maxField := &"max" " := " num
syntax testsField := &"tests" " := " num
syntax configField := minField <|> maxField <|> testsField
syntax sizeConfig := atomic("(" configField) ("," configField)* ")"

/-- Property-based testing for a proposition over inductive relations. The `min`, `max` and
    `tests` fields are each optional and may appear in any order, e.g.
    `specimen_test (min := 5, max := 200, tests := 500) (prop)`. -/
syntax (name := specimenTestCmd) "specimen_test " (sizeConfig)? term : command

/-- Recursively search a syntax tree for a node of the given kind, returning its num arg. -/
private partial def findFieldNum (stx : Syntax) (kind : Name) : Option Nat :=
  if stx.getKind == kind then
    -- Field is `&"<name>" " := " num`, so num is the last arg
    stx.getArgs.back?.bind (·.isNatLit?)
  else
    stx.getArgs.foldl (fun acc arg => acc <|> findFieldNum arg kind) none

/-- Extract the numeric value of a `min`/`max`/`tests` field from a `sizeConfig` node. -/
private def extractSizeField (cfg : Syntax) (fieldName : String) : Option Nat :=
  let kind := match fieldName with
    | "min" => `Specimen.Tactic.minField
    | "max" => `Specimen.Tactic.maxField
    | _ => `Specimen.Tactic.testsField
  findFieldNum cfg kind

/-- Modules whose datatypes come with their instances, or are not the user's to derive for. -/
private def libraryPrefixes : List Name :=
  [`Init, `Lean, `Std, `Batteries, `Mathlib, `Plausible, `Basalt, `Specimen, `Aesop, `Qq]

/-- Relations reached through a class method, such as `y ∈ l` (`Membership.mem`), restated as the
    inductive the instance defines them by (`List.Mem y l`), which a schedule can derive producers
    and checkers for. Likewise a user's definition that abbreviates a relation
    (`def WellTyped e t := HasTy [] e t`). Only where the unfolding lands on an inductive proposition;
    the order and equality classes are left alone, since schedules handle them directly. -/
def unfoldClassRelations (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let some f := e.getAppFn.constName? | return .continue
    if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne].contains f then return .continue
    let env ← getEnv
    let unfolded? ← if env.isProjectionFn f then unfoldProjInst? e
      else do
        let some (.defnInfo _) := env.find? f | return .continue
        if let some idx := env.getModuleIdxFor? f then
          if libraryPrefixes.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!) then return .continue
        unless ← isProp e do return .continue
        delta? e
    let some e' := unfolded? | return .continue
    let e' := e'.headBeta
    let some g := e'.getAppFn.constName? | return .continue
    let .inductInfo _ ← getConstInfo g | return .continue
    unless ← isProp e' do return .continue
    return .visit e')

/-- The user's datatypes `tys` are built from, each after the datatypes its constructors' fields
    use, so a derived instance finds its fields' instances, and those the relations in `tys` mention
    in their rules. A user datatype is an inductive in a
    `Type` declared outside the libraries (`libraryPrefixes`) and not a class. -/
partial def userDataTypes (tys : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let isUser (n : Name) : MetaM Bool := do
    let .inductInfo _ ← getConstInfo n | return false
    if isClass env n then return false
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if libraryPrefixes.any (·.isPrefixOf mod) then return false
    return true
  -- A relation is searched for the datatypes its rules mention, and is not itself one.
  let isData (n : Name) : MetaM Bool := do
    forallTelescopeReducing (← getConstInfoInduct n).type fun _ s => return !s.isProp
  -- The constants in `e`, looking inside abbreviations such as `abbrev Packet := Node × Msg`.
  let constants (e : Expr) : MetaM (Array Name) := do
    let e ← Core.transform e (pre := fun e => do
      let some n := e.getAppFn.constName? | return .continue
      unless ← isReducible n do return .continue
      let some e' ← delta? e | return .continue
      return .visit e'.headBeta)
    return e.getUsedConstants
  let rec visit (n : Name) (acc : Array Name × NameSet) : MetaM (Array Name × NameSet) := do
    if acc.2.contains n then return acc
    let mut acc := (acc.1, acc.2.insert n)
    let .inductInfo info ← getConstInfo n | return acc
    for c in info.ctors do
      for m in ← constants (← getConstInfo c).type do
        if m != n && (← isUser m) then acc ← visit m acc
    return (if ← isData n then acc.1.push n else acc.1, acc.2)
  let mut acc : Array Name × NameSet := (#[], {})
  for ty in tys do
    for n in ← constants (← instantiateMVars ty) do
      if ← isUser n then acc ← visit n acc
  return acc.1

/-- Whether `cls` has an instance at `T`, its type parameters given instances of `cls` too. -/
def hasInstanceAt (cls T : Name) : MetaM Bool := do
  let info ← getConstInfoInduct T
  let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  forallTelescopeReducing info.type fun xs _ => do
    let rec go (i : Nat) (insts : Array Expr) : MetaM Bool := do
      if h : i < xs.size then
        if (← inferType xs[i]).isSort then
          let some instTy ← try some <$> mkAppM cls #[xs[i]] catch _ => pure none
            | go (i + 1) insts
          withLocalDecl `inst .instImplicit instTy fun inst => go (i + 1) (insts.push inst)
        else go (i + 1) insts
      else
        try return (← synthInstance? (← mkAppM cls #[mkAppN (.const T us) xs])).isSome
        catch _ => return false
    go 0 #[]

/-- Derive what a run needs of each user datatype among its variables' types that lacks it: `Repr`
    to print a counterexample, `DecidableEq` for checkers' equalities, `Shrinkable` to shrink, and
    the unconstrained generator of the path in use (`Basalt.ArbitrarySized` under
    `specimen.emitBasalt`, else Plausible's `Arbitrary`). A derivation that fails leaves no message:
    what then goes missing is reported where it is needed. -/
def ensureDataInstances (tys : Array Expr) : CommandElabM Unit := do
  let basalt := Lean.Option.get (← getOptions) specimen.emitBasalt
  let gen := if basalt then Name.mkStr2 "Basalt" "ArbitrarySized" else ``Plausible.Arbitrary
  let classes := [``Repr, ``DecidableEq, ``Plausible.Shrinkable, gen].filter ((← getEnv).contains ·)
  for T in ← liftTermElabM (userDataTypes tys) do
    for cls in classes do
      if ← liftTermElabM (hasInstanceAt cls T) then continue
      let saved ← get
      let errs := (← get).messages.toList.filter (·.severity == .error) |>.length
      try
        elabCommand (← `(command| deriving instance $(mkIdent cls):ident for $(mkIdent T):ident))
      catch _ => pure ()
      if ((← get).messages.toList.filter (·.severity == .error) |>.length) > errs then
        set saved

/-- A finished `specimen_test` run: the loop's report, with what is needed to read it back. -/
structure SpecimenRun where
  report : Specimen.TestReport
  /-- The proposition's variables, in the order of `report.counterexample`. -/
  varNames : List Name
  seed : Nat
  /-- Wall-clock time of the whole run (derivation, compilation and testing), in milliseconds. -/
  ms : Nat

/-- The counterexample, as each variable's name and the `repr` of its value, if one was found. -/
def SpecimenRun.counterexample? (r : SpecimenRun) : Option (List (Name × String)) :=
  if r.report.message.startsWith "Found counter-example!" then
    some (r.varNames.zip r.report.counterexample)
  else none

/-- The verdict of a run with no hypotheses left out: a counterexample, a pass, or (no input
    satisfied the hypotheses) nothing tested. -/
def SpecimenRun.verdict (r : SpecimenRun) : String :=
  if r.counterexample?.isSome then "counterexample"
  else if r.report.passed == 0 then "no_tests"
  else "pass"

/-- The `specimen-verdict:` line (`specimen.verdict`). `extra` adds fields, such as the tactic's
    left-out hypotheses. -/
def verdictLine (verdict : String) (run? : Option SpecimenRun) (extra : List (String × Json) := []) :
    String :=
  let runFields : List (String × Json) := match run? with
    | none => []
    | some r =>
      [("passed", toJson r.report.passed), ("refuted", toJson r.report.refuted),
       ("exhausted", toJson r.report.exhausted), ("aborted", toJson r.report.aborted),
       ("shrinks", toJson r.report.shrinks), ("seed", toJson r.seed), ("ms", toJson r.ms)] ++
      (if r.report.shrinkTrace.isEmpty then [] else
        [("shrinkTrace", toJson r.report.shrinkTrace),
         ("shrinkAttempts", toJson r.report.shrinkAttempts),
         ("shrinkLimitReached", toJson r.report.shrinkLimitReached),
         ("variables", toJson (r.varNames.map Name.toString))]) ++
      match r.counterexample? with
      | some cex => [("counterexample", Json.mkObj (cex.map fun (n, v) => (n.toString, toJson v)))]
      | none => []
  "specimen-verdict: " ++ (Json.mkObj ([("verdict", toJson verdict)] ++ runFields ++ extra)).compress

/-- The verdict of a run that threw: no schedule, out of time, or another error. -/
def verdictOfError (msg : String) : String :=
  if (msg.splitOn "unable to compute a testing schedule").length > 1 then "unschedulable"
  else if (msg.splitOn "did not finish within").length > 1 then "timeout"
  else "error"

/-- Run the compiled test loop, giving up if it outlives `specimen.testTimeoutMs`.

    The loop is an `IO` action produced by `evalExpr`, so it runs in the IR interpreter outside the
    elaborator's reach: Lean's heartbeat limit does not apply to it, and a generator that explores
    a combinatorial space can hold the build for as long as it likes. Running it as a task and
    waiting with a deadline turns that into a reported failure.

    The error names the seed, so the run can be repeated with `set_option specimen.testSeed`. A
    task cannot be interrupted from outside while it is inside interpreted code, so the abandoned
    work continues until the file is finished; what this buys is a build that fails with a
    diagnosis rather than one that never finishes. -/
private def runWithinBudget (prop : TSyntax `term) (seed : Nat)
    (action : IO.Ref (Option Specimen.TestReport) → IO Specimen.TestReport) :
    CommandElabM Specimen.TestReport := do
  let budgetMs := Lean.Option.get (← getOptions) specimen.testTimeoutMs
  let shrinkMs := Lean.Option.get (← getOptions) specimen.shrinkTimeoutMs
  let best ← IO.mkRef none
  if budgetMs == 0 && shrinkMs == 0 then
    return (← action best)
  let task ← IO.asTask (action best)
  let start ← IO.monoMsNow
  let mut shrinkStart : Option Nat := none
  repeat
    if ← IO.hasFinished task then
      return (← IO.ofExcept task.get)
    let now ← IO.monoMsNow
    let outOfTime := budgetMs != 0 && now - start ≥ budgetMs
    -- A counterexample being shrunk is already a result: running out of time costs only its size.
    if let some report ← best.get then
      let since := shrinkStart.getD now
      shrinkStart := some since
      if outOfTime || (shrinkMs != 0 && now - since ≥ shrinkMs) then
        IO.cancel task
        return { report with message := report.message ++ "\n(shrinking stopped: out of time)" }
    if outOfTime then
      IO.cancel task
      throwError "specimen: testing {prop} did not finish within {budgetMs}ms \
        (specimen.testTimeoutMs).\n\
        The generator for this proposition is exploring more than the budget allows, which at a \
        large size can mean a space it cannot finish. Reproduce this run with \
        `set_option specimen.testSeed {seed}`, then lower `max` or raise the budget."
    IO.sleep 25
  throwError "specimen: unreachable"

/-- Test `prop` as `specimen_test` does. Returns the counterexample, as each variable's name and the
    `repr` of its value, or `none` when every test passed. `quiet` logs nothing, for a caller that
    only wants the verdict. -/
unsafe def runSpecimenTest (cfg : Option Syntax) (prop : TSyntax `term) (quiet : Bool := false) :
    CommandElabM SpecimenRun := do
  let runStart ← IO.monoMsNow
  let minSize : Nat := match cfg with
    | some c => (extractSizeField c "min").getD 1
    | none => 1
  let maxSize : Nat := match cfg with
    | some c => (extractSizeField c "max").getD 100
    | none => 100
  let numTests : Nat := match cfg with
    | some c => (extractSizeField c "tests").getD 100
    | none => 100
  let memo ← IO.mkRef ({} : Std.HashMap SpecKey MemoEntry)

  -- Elaborate the proposition and compute its schedule
  let scheduleStartTime ← IO.monoNanosNow
  -- Include the proposition itself: equality can mention a result datatype absent from
  -- every quantified variable's type, but its checker still needs DecidableEq.
  let dataTys ← liftTermElabM do
    let e ← elabTerm prop (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    forallTelescopeReducing e fun xs _ => do
      let tys ← xs.filterMapM fun x => do
        let t ← inferType x
        return if ← isProp t then none else some t
      return tys.push e
  ensureDataInstances dataTys
  let walkSteps := Lean.Option.get (← getOptions) specimen.walk
  if walkSteps != 0 && Lean.Option.get (← getOptions) specimen.emitBasalt then
    for R in (dataTys.back?.map (·.getUsedConstants)).getD #[] do
      if (← getEnv).find? R matches some (.inductInfo _) then
        let seed := max 1 (Lean.Option.get (← getOptions) specimen.testSeed)
        if Lean.Option.get (← getOptions) specimen.steer then deriveSteeredWalk R prop walkSteps seed
        else deriveWalk R walkSteps seed
  let scheduleResult ← withScope (fun scope => { scope with opts := scope.opts.set `specimen.multiOutput true }) do
    liftTermElabM do
      let e ← elabTerm prop (some (mkSort .zero))
      -- Pending instances (the `Membership` of `y ∈ l ++ [3]` waits on `++`'s output type) are
      -- synthesized first, so the unfolding sees them.
      Term.synthesizeSyntheticMVarsNoPostponing
      let tgt ← unfoldClassRelations (← instantiateMVars e)
      let termElabCtx ← readThe Lean.Elab.Term.Context
      let deriveDep : SpecKey → MetaM Unit := fun depKey => do
        let _ ← (deriveBestInductiveSchedule depKey memo).run termElabCtx
      -- A shape the scheduler cannot represent (an `∃`, a lambda in an argument) surfaces as an
      -- internal error; it is reported as what it is, a proposition with no schedule.
      try getTheoremSchedule tgt (memoRef := some memo) (deriveDep := deriveDep)
      catch e => throwError "specimen: unable to compute a testing schedule for this proposition: \
        {e.toMessageData}"
  let scheduleEndTime ← IO.monoNanosNow
  let scheduleTimeUs := (scheduleEndTime - scheduleStartTime) / 1000

  match scheduleResult with
  | none => throwError "specimen: unable to compute a testing schedule for this proposition.\n\
      It must be of the form `∀ x₁ ... xₙ, H₁ → ... → Hₘ → C` where\n\
      the hypotheses and conclusion involve inductive relations."
  | some (steps, sort, varNamesTypes, schedulesConsidered, theoremScore) =>
    -- Ensure the conclusion's relation has a DecOpt instance derived
    match sort with
    | .TheoremSchedule (conclusionName, _) true =>
      withScope (fun scope => { scope with opts := scope.opts.set `specimen.multiOutput true }) do
        liftTermElabM do
          let conclusionKey : SpecKey := { inductiveName := conclusionName, outputIndices := [], deriveSort := .Checker }
          let termElabCtx ← readThe Lean.Elab.Term.Context
          let _ ← (deriveBestInductiveSchedule conclusionKey memo).run termElabCtx
    | _ => pure ()

    -- Derive DecOpt checkers for all hypothesis relations (needed by validShrinks/shrinkDiag)
    for step in steps do
      match step with
      | .SuchThat _ (.NonRec (hypName, _)) _ =>
        withScope (fun scope => { scope with opts := scope.opts.set `specimen.multiOutput true }) do
          liftTermElabM do
            let hypCheckerKey : SpecKey := { inductiveName := hypName, outputIndices := [], deriveSort := .Checker }
            let termElabCtx ← readThe Lean.Elab.Term.Context
            let _ ← (deriveBestInductiveSchedule hypCheckerKey memo).run termElabCtx
      | .Check (.NonRec (hypName, _)) _ =>
        withScope (fun scope => { scope with opts := scope.opts.set `specimen.multiOutput true }) do
          liftTermElabM do
            let hypCheckerKey : SpecKey := { inductiveName := hypName, outputIndices := [], deriveSort := .Checker }
            let termElabCtx ← readThe Lean.Elab.Term.Context
            let _ ← (deriveBestInductiveSchedule hypCheckerKey memo).run termElabCtx
      | _ => pure ()

    let directDeps : Array ScheduleDep := (collectNonRecDeps steps).toArray
    -- As in `derive_mutual`: a schedule chosen before a mode it uses was found infinite is chosen again.
    -- Without this, a rule may guess a value and then check it where it could have produced it.
    if Lean.Option.get (← getOptions) specimen.emitTotal then
      withScope (fun scope => { scope with opts := scope.opts.set `specimen.multiOutput true }) do
        finitenessFixpoint memo <| directDeps.toList.filterMap fun dep =>
          if dep.kind == DepKind.relation || dep.kind == DepKind.checker then
            some { inductiveName := dep.inductiveName, outputIndices := dep.outputIndices, deriveSort := dep.deriveSort }
          else none
    let finalMemo ← memo.get
    let mut usedKeys : Std.HashSet SpecKey := {}
    -- Include the conclusion checker in the used keys
    match sort with
    | .TheoremSchedule (conclusionName, _) true =>
      let conclusionKey : SpecKey := { inductiveName := conclusionName, outputIndices := [], deriveSort := .Checker }
      usedKeys := collectUsedDeps conclusionKey finalMemo usedKeys
    | _ => pure ()
    -- Include hypothesis checkers (for validShrinks)
    for step in steps do
      match step with
      | .SuchThat _ (.NonRec (hypName, _)) _ =>
        let hypCheckerKey : SpecKey := { inductiveName := hypName, outputIndices := [], deriveSort := .Checker }
        usedKeys := collectUsedDeps hypCheckerKey finalMemo usedKeys
      | .Check (.NonRec (hypName, _)) _ =>
        let hypCheckerKey : SpecKey := { inductiveName := hypName, outputIndices := [], deriveSort := .Checker }
        usedKeys := collectUsedDeps hypCheckerKey finalMemo usedKeys
      | _ => pure ()
    for dep in directDeps do
      if dep.kind == DepKind.relation || dep.kind == DepKind.checker then
        let depKey : SpecKey := { inductiveName := dep.inductiveName, outputIndices := dep.outputIndices, deriveSort := dep.deriveSort }
        usedKeys := collectUsedDeps depKey finalMemo usedKeys

    -- Compile & emit all dependency instances using the SAME machinery as derive_mutual
    -- (so mutually-recursive components — e.g. the two modes of `typing` — go into a
    -- single `mutual … end` block with a consistent sibling-name mapping).
    let components := computeSpecSCC usedKeys.toList finalMemo
    let debugLog := Lean.Option.get (← getOptions) specimen.debug
    if debugLog then
      logInfo m!"specimen: {components.length} SCC components, {usedKeys.size} used keys"
      for comp in components do
        let compDesc := comp.map (fun k =>
          m!"{k.inductiveName} outputs={k.outputIndices} sort={repr k.deriveSort}")
        logInfo m!"  component: {compDesc}"
    let constraintMap ← liftTermElabM <| propagateConstraints components finalMemo
    let (compiledComponents, compiledCodeMap) ←
      compileSpecComponents components finalMemo constraintMap
    emitSpecComponents compiledComponents .global

    -- Compile the theorem schedule into a checker def (before widget so we can show the code)
    let defName ← liftTermElabM (Lean.Core.mkFreshUserName `specimen_theorem_checker)
    let varNames := varNamesTypes.map Prod.fst
    let varTypes := varNamesTypes.map Prod.snd
    -- Under `specimen.emitBasalt` the theorem checker is itself a Basalt generator, run at
    -- `Specimen.Sampler`: it draws its hypotheses from their `BacktrackGenFor` instances and its
    -- unconstrained variables from `Basalt.ArbitrarySized`, with no Plausible bridge in between.
    -- Otherwise it is the Plausible harness, in `Plausible.Gen`, looking producers up through
    -- `ArbitrarySizedSuchThat`. `compileTheoremDef` sets the option itself for the Basalt form,
    -- so it is cleared here for the other.
    let basalt := Lean.Option.get (← getOptions) specimen.emitBasalt
    let defCmd ← withScope (fun scope => { scope with
        opts := (scope.opts.set `specimen.multiOutput true).set `specimen.emitBasalt false }) do
      liftTermElabM <| compileTheoremDef steps sort (mkSort .zero) defName varNames varTypes basalt
    let theoremCodeStr ← liftTermElabM <| try
      let fmt ← Lean.PrettyPrinter.ppCommand defCmd
      pure fmt.pretty
    catch _ => pure "(failed to pretty-print)"
    if debugLog then
      logInfo m!"── emitting theorem checker {defName}:\n{theoremCodeStr}"
    elabCommand defCmd

    -- Compile the validShrinks function
    let shrinkBreadth := Lean.Option.get (← getOptions) specimen.shrinkBreadth
    let shrinksName ← liftTermElabM (Lean.Core.mkFreshUserName `specimen_valid_shrinks)
    let shrinksCmd ← liftTermElabM <| compileShrinkCandidatesDef steps sort shrinksName varNames varTypes shrinkBreadth
    elabCommand shrinksCmd

    -- Compile the shrink diagnostic function (for HTML trace)
    let shrinkDiagName ← liftTermElabM (Lean.Core.mkFreshUserName `specimen_shrink_diag)
    let shrinkDiagCmd ← liftTermElabM <| compileShrinkDiagDef steps sort shrinkDiagName varNames varTypes shrinkBreadth
    elabCommand shrinkDiagCmd

    -- Build rich HTML widget (emitted after test result for better infoview order)
    let richOutput := Lean.Option.get (← getOptions) specimen.richOutput
    let widgetMsg ← if richOutput then
      some <$> liftTermElabM
        (theoremWidgetHtml steps sort theoremScore scheduleTimeUs schedulesConsidered
          theoremCodeStr finalMemo usedKeys components compiledCodeMap)
    else pure none

    -- Run the test loop
    let checkerIdent : TSyntax `term := mkIdent defName
    let shrinksIdent : TSyntax `term := mkIdent shrinksName
    let diagIdent : TSyntax `term := mkIdent shrinkDiagName

    -- Seed the draws. A fixed seed makes the run reproducible, so a pathological draw is
    -- either always there or never, rather than appearing in one run out of a hundred. Zero
    -- draws a seed, keeping interactive use varied, and the drawn seed is reported with a
    -- counterexample so that run can be repeated.
    let configuredSeed := Lean.Option.get (← getOptions) specimen.testSeed
    let seed ← if configuredSeed == 0 then IO.rand 1 1000000000 else pure configuredSeed
    let testExpr ← buildTestExpr varNames varTypes checkerIdent shrinksIdent diagIdent
      minSize maxSize numTests richOutput seed (configuredSeed == 0) basalt

    -- Synthesize pending instance/default metavariables and instantiate before evaluating: `evalExpr`
    -- rejects a term with metavariables, and since Lean v4.34 `elabTerm` leaves them postponed.
    let e ← liftTermElabM do
      let e ← Term.elabTerm testExpr none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let expectedType ← liftTermElabM <| inferType e
    let action ← liftTermElabM <| unsafe Lean.Meta.evalExpr
      (IO.Ref (Option Specimen.TestReport) → IO Specimen.TestReport) expectedType e
    let report ← runWithinBudget prop seed action
    let resultMsg := report.message
    let shrinkTree := report.shrinkTree
    let run : SpecimenRun := { report, varNames, seed, ms := (← IO.monoMsNow) - runStart }
    if quiet then return run

    -- Emit the test result first (appears at top of infoview)
    if resultMsg.startsWith "Found counter-example!" then
      logError resultMsg
    else
      logInfo resultMsg

    -- Build shrink tree HTML widget if there was shrinking
    if !shrinkTree.isEmpty then
      let shrinkHtml ← liftTermElabM (shrinkTreeHtml shrinkTree)
      logInfo shrinkHtml

    -- Emit the main widget after test result
    if let some msg := widgetMsg then
      logInfo msg
    return run

@[command_elab specimenTestCmd]
unsafe def elabSpecimenTest : CommandElab := fun stx => do
  match stx with
  | `(specimen_test $[$cfg:sizeConfig]? $prop:term) =>
    let verdict := Lean.Option.get (← getOptions) specimen.verdict
    try
      let run ← runSpecimenTest (cfg.map (·.raw)) prop
      if verdict then logInfo (verdictLine run.verdict run)
    catch e =>
      if verdict then
        logInfo (verdictLine (verdictOfError (← e.toMessageData.toString)) none)
      throw e
  | _ => throwUnsupportedSyntax

/-- Run a `CommandElabM` action from within `CoreM`, building a command context/state
    from the current core context/state and syncing the environment, name generators,
    messages, traces, and info trees back afterward.

    This is the inverse of `Lean.Elab.Command.runCore` (which runs `CoreM` inside
    `CommandElabM`). It lets the `specimen` tactic reuse the `specimen_test` command
    logic (which emits derived instances via `elabCommand`). -/
def runCommandElabMInCore (x : CommandElabM α) : CoreM α := do
  let coreCtx ← readThe Core.Context
  let coreState ← getThe Core.State
  let opts ← getOptions
  let cmdCtx : Lean.Elab.Command.Context := {
    fileName       := coreCtx.fileName
    fileMap        := coreCtx.fileMap
    currRecDepth   := coreCtx.currRecDepth
    currMacroScope := coreCtx.currMacroScope
    ref            := coreCtx.ref
    snap?          := none
    cancelTk?      := coreCtx.cancelTk?
  }
  -- Preserve the current namespace and open declarations so name resolution
  -- inside the emitted commands matches the tactic's context.
  let scope : Lean.Elab.Command.Scope := {
    header       := ""
    opts         := opts
    currNamespace := coreCtx.currNamespace
    openDecls    := coreCtx.openDecls
  }
  let cmdState : Lean.Elab.Command.State := {
    env            := coreState.env
    messages       := coreState.messages
    scopes         := [scope]
    nextMacroScope := coreState.nextMacroScope
    maxRecDepth    := coreCtx.maxRecDepth
    ngen           := coreState.ngen
    auxDeclNGen    := coreState.auxDeclNGen
    infoState      := coreState.infoState
    traceState     := coreState.traceState
  }
  match (← liftM <| EIO.toIO' <| (x cmdCtx).run cmdState) with
  | .error e => throw e
  | .ok (a, sNew) =>
    modifyThe Core.State fun s => { s with
      env            := sNew.env
      messages       := sNew.messages
      nextMacroScope := sNew.nextMacroScope
      ngen           := sNew.ngen
      auxDeclNGen    := sNew.auxDeclNGen
      infoState      := sNew.infoState
      traceState     := sNew.traceState
    }
    return a

/-- Property-based testing of the current proof goal.

    Closes the goal over its local hypotheses with `mkForallFVars`, leaving the proof state
    untouched, then tests the result as `specimen_test` does. Derived generators and checkers
    live in the environment only for the duration of the test.

    This is a diagnostic: it reports whether a counterexample was found and neither alters
    the goal nor claims to prove it. Accepts the same size configuration as `specimen_test`,
    e.g. `specimen (min := 5, max := 200)`. -/
syntax (name := specimenTac) "specimen" (sizeConfig)? : tactic

@[tactic specimenTac]
unsafe def evalSpecimenTac : Tactic := fun stx => do
  match stx with
  | `(tactic| specimen $[$cfg:sizeConfig]?) => withMainContext do
    -- Build the closed ∀-proposition from the goal + local hypotheses WITHOUT
    -- mutating the proof state (no revert): abstract the local fvars over the target.
    let tgt ← instantiateMVars (← getMainTarget)
    let hyps := (← getLocalHyps)
    -- A hypothesis that is itself a `∀` or an implication (an induction hypothesis, a lemma in
    -- context) is not something a schedule can generate or check, so it is left out of the tested
    -- proposition. Leaving one out only weakens what the inputs must satisfy: a pass still stands,
    -- but a counterexample may violate it, which is said alongside it. One the goal or a kept
    -- hypothesis mentions is kept.
    let mut kept : Array Expr := #[]
    let mut dropped : Array Expr := #[]
    for h in hyps do
      let ty ← instantiateMVars (← inferType h)
      if (← isProp ty) && ty.consumeMData.isForall then dropped := dropped.push h
      else kept := kept.push h
    let mentioned : Array Expr := (← kept.mapM fun h => do instantiateMVars (← inferType h)).push tgt
    let stillDropped := dropped.filter fun h => !mentioned.any (·.containsFVar h.fvarId!)
    let fvars := hyps.filter (fun h => !stillDropped.contains h)
    let closedProp ← instantiateMVars (← mkForallFVars fvars tgt)
    let droppedNames ← stillDropped.mapM fun h => return (← h.fvarId!.getUserName)
    -- Delaborate the closed proposition into a term syntax
    let tgtStx ← PrettyPrinter.delab closedProp
    let cfgRaw := cfg.map (·.raw)
    -- Inside a proof the enclosing declaration elaborates on an async branch that limits
    -- `addDecl` to that declaration's name prefix (`Environment.AsyncContext.mayContain`),
    -- while derived instances are named after their types. Unlocking is safe because the
    -- defs are transient: the goal stays open and `savedEnv` is restored below.
    let runTest (prop : TSyntax `term) (quiet : Bool) : TacticM SpecimenRun := do
      let savedEnv ← getEnv
      try
        modifyEnv (·.unlockAsync)
        let r ← runCommandElabMInCore (runSpecimenTest cfgRaw prop quiet)
        setEnv savedEnv
        return r
      catch e =>
        setEnv savedEnv
        throw e
    let verdictOn := Lean.Option.get (← getOptions) specimen.verdict
    let run ← try runTest tgtStx false
      catch e =>
        if verdictOn then logInfo (verdictLine (verdictOfError (← e.toMessageData.toString)) none)
        throw e
    let names := ", ".intercalate (droppedNames.toList.map (·.toString))
    -- Each left-out hypothesis, with whether it holds at the counterexample, for the verdict line.
    let droppedJson (statuses : List (Name × String × Option String)) : List (String × Json) :=
      if droppedNames.isEmpty then [] else
      [("dropped", Json.arr (statuses.map fun (n, st, w) =>
        Json.mkObj ([("name", toJson n.toString), ("status", toJson st)] ++
          match w with | some w => [("witness", toJson w)] | none => [])).toArray)]
    let finish (verdict : String) (statuses : List (Name × String × Option String)) : TacticM Unit :=
      if verdictOn then logInfo (verdictLine verdict run (droppedJson statuses)) else pure ()
    let some cex := run.counterexample? | do
      unless droppedNames.isEmpty do
        logInfo m!"specimen: tested without {names} (∀-hypotheses it cannot generate or check)"
      finish run.verdict (droppedNames.toList.map (·, "skipped", none))
    if droppedNames.isEmpty then
      finish "counterexample" []
      return
    -- A counterexample found without the dropped hypotheses: test each of them at it. One that fails
    -- there makes the counterexample spurious for this goal; if it is an induction hypothesis, its
    -- failure says the statement being proved by induction is itself false, at a smaller input.
    let dataVars ← fvars.filterM fun h => return !(← isProp (← inferType h))
    let values? : Option (Array Expr) ← if dataVars.size != cex.length then pure none else
      try
        some <$> (dataVars.zip cex.toArray).mapM fun (h, (_, repr)) => do
          let stx ← match Parser.runParserCategory (← getEnv) `term repr with
            | .ok stx => pure stx
            | .error err => throwError err
          let v ← Term.elabTermEnsuringType stx (← inferType h)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars v
      catch _ => pure none
    let some values := values? | do
      logWarning m!"specimen: tested without {names} (∀-hypotheses it cannot generate or check); \
        the counterexample may violate them"
      finish "counterexample_unverified" (droppedNames.toList.map (·, "untested", none))
    let mut statuses : Array (Name × String × Option String) := #[]
    for (h, n) in stillDropped.zip droppedNames do
      let ty := (← instantiateMVars (← inferType h)).replaceFVars dataVars values
      if ty.hasFVar then
        logWarning m!"specimen: tested without {n}; it could not be checked at the counterexample"
        statuses := statuses.push (n, "untested", none)
        continue
      let (msg, status) ← try
          let hrun ← runTest (← PrettyPrinter.delab ty) true
          match hrun.counterexample? with
          | some hcex =>
            let at_ := ", ".intercalate (hcex.map fun (x, v) => s!"{x} := {v}")
            let at_ := if at_.isEmpty then "as stated" else at_
            pure (m!"specimen: tested without {n}, which is FALSE at this counterexample \
              ({at_}): the counterexample does not satisfy the goal's hypotheses. If {n} is an \
              induction hypothesis, the statement being proved by induction is false there; \
              generalize or strengthen it.", (n, "false", some at_))
          | none =>
            if hrun.report.passed == 0 then
              pure (m!"specimen: tested without {n}; no input satisfied its own hypotheses at this \
                counterexample, so whether it holds there is unknown", (n, "untested", none))
            else
              pure (m!"specimen: tested without {n}; it holds at this counterexample (tested), so \
                the counterexample stands", (n, "holds", none))
        catch e => pure (m!"specimen: tested without {n}; it could not be tested at the \
          counterexample ({e.toMessageData})", (n, "untested", none))
      logWarning msg
      statuses := statuses.push status
    let verdict :=
      if statuses.any (·.2.1 == "false") then "spurious"
      else if statuses.all (·.2.1 == "holds") then "counterexample"
      else "counterexample_unverified"
    finish verdict statuses.toList
  | _ => throwUnsupportedSyntax

end Specimen.Tactic
