import Specimen.Scoring

/-!
# `Scoring.InversionAwareScore`

`BudgetAwareScore` with one more term, `inversion`, ranked with `selectivity` (above `density`): a
generator's schedule that produces a value elsewhere — a free draw, or another relation — and then
makes the relation being derived hit it exactly, or checks it with a relation that could have
produced it.

The common case is capabilities: `iteTt`, under `BudgetAwareScore`, draws `c₁` from `CapMerge` and
then asks the recursive call for an `x₁` whose capabilities are exactly `c₁`, rather than producing
`x₁` and `c₁` together and merging forward. Under a free draw that has no meaningful generator (an
`Expr`, a `Key`) such a schedule never succeeds, and it needs a mode of the relation with that output
as an input, which the forward schedule does not.

The same holds across relations: a value built from a free draw — drawn here, or taken from an
output position another relation's mode builds from one (`InductiveSchedule.inventedOutputIdxs`) —
handed as an input to a call that is not total in it. `iteAnyBool`'s `CapMerge (id c₁) c₂ c₁₂`
invents `c₂` (its `right` rule draws an `Expr` and a `Key`) and then asks `ReachExpr` for a branch
whose capabilities are exactly `c₂`; producing `c₂` with the branch and merging after does not. A
callee whose mode is unknown, or provisional in bound mode, is read at its best: total, inventing
nothing. Fabrication in this sense is not charged by `fabrication`, which counts only for checkers
and enumerators.

Like `selectivity`, the term corrects `density`, which rewards the free producer; unlike it, the
right producer is not a finite pin but a call of the relation itself. It is not part of `badness`,
so a constructor with no other schedule keeps its weight.

The bundle searches without pruning (`PruneStrategy.noPruning`): the search tree scores orderings of
a subset of the premises, and with multi-output steps adding a premise can change what an earlier
one produces — `restTt`'s recursive call produces `tyNext` and `cr` until `GetAttrOn` is placed before
it — so a bound on a subset is not a bound on its extensions.
-/

namespace Scoring

open Lean Meta Schedules

structure InversionAwareScore where
  base : BudgetAwareScore := {}
  inversion : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for InversionAwareScore

instance : Ord InversionAwareScore where
  compare a b :=
    -- `unbounded` first, as in `BudgetAwareScore`.
    (compare a.base.unbounded b.base.unbounded).then <|
    (compare a.base.guesses b.base.guesses).then <|
    (compare (a.base.selectivity + a.inversion) (b.base.selectivity + b.inversion)).then
      (compare a.base b.base)

instance : LT InversionAwareScore := ltOfOrd

instance : Scorable InversionAwareScore where
  empty := {}
  combine a b := { base := Scorable.combine a.base b.base, inversion := a.inversion + b.inversion }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { base := Scorable.uncoveredPenalty }
  worst := { base := Scorable.worst, inversion := 100 }
  badness s := Scorable.badness s.base

/-- A call of another mode of the relation being derived, with its full argument list. The mode's own
recursion (`Rec`) is never handed a value at an output: its arguments are only its inputs. `Rec` and
`MutRec` name a worker, not a relation, so they are told apart by constructor, not by name. -/
private def otherModeCall (key : SpecKey) : Source → Option (List ConstructorExpr)
  | .NonRec (relName, args) => if relName == key.inductiveName then some args else none
  | _ => none

/-- Whether `src` calls the relation being derived: its own recursion, or another mode of it. -/
private def isSelfCall (key : SpecKey) : Source → Bool
  | .Rec .. => true
  | .NonRec (relName, _) => relName == key.inductiveName
  | .MutRec .. => false

/-- The inversions of a generator schedule within the relation being derived (see the module
docstring); the scorer, `InversionState.push`, also counts those across relations, which need the
memo. -/
def inversionOf (key : SpecKey) (steps : List ScheduleStep) : Nat := Id.run do
  if key.deriveSort != .Generator then return 0
  let mut produced : Std.HashSet Name := {}
  let mut fromSelf : Std.HashSet Name := {}
  let mut inversion := 0
  for step in steps do
    let src? : Option Source := match step with
      | .SuchThat _ src _ => some src | .Check src _ => some src | _ => none
    if let some src := src? then
      -- handed to a call of this relation at an argument this mode outputs
      if let some args := otherModeCall key src then
        for p in key.outputIndices do
          match args[p]? with
          | some (.Unknown v) =>
            if produced.contains v && !fromSelf.contains v then inversion := inversion + 1
          | _ => pure ()
    -- checked by another relation, which could have produced it
    if let .Check (.NonRec (relName, args)) _ := step then
      if relName != key.inductiveName then
        if (args.flatMap varsInConstructorExpr).any (fun v => produced.contains v && !fromSelf.contains v) then
          inversion := inversion + 1
    match step with
    | .Unconstrained n _ _ => produced := produced.insert n
    | .SuchThat outputs src _ =>
      for (n, _) in outputs do
        produced := produced.insert n
        if isSelfCall key src then fromSelf := fromSelf.insert n
    | _ => pure ()
  return inversion

private partial def patNames : Pattern → List Name
  | .UnknownPattern u => [u]
  | .CtorPattern _ ps => ps.flatMap patNames
  | .LitPattern _ => []

/-- Whether a pattern can fail: a literal, or a constructor of a type with more than one. -/
private partial def refutable : Pattern → MetaM Bool
  | .UnknownPattern _ => pure false
  | .LitPattern _ => pure true
  | .CtorPattern c ps => do
    let many : Bool ← match (← getEnv).find? c with
      | some (.ctorInfo ci) => match (← getEnv).find? ci.induct with
        | some (.inductInfo ii) => pure (decide (ii.ctors.length > 1))
        | _ => pure true
      | _ => pure true
    if many then return true
    ps.anyM refutable

private def argsOf : Source → List ConstructorExpr
  | .NonRec (_, args) | .Rec _ args | .MutRec _ args => args

private def generatedVarDeps (inputVars : Std.HashSet Name) (src : Source) : Nat :=
  (argsOf src |>.flatMap varsInConstructorExpr).filter (!inputVars.contains ·) |>.length

private def localityOf (key : SpecKey) (src : Source) : CallLocality :=
  match src with
  | .Rec .. | .MutRec .. => .Internal
  | .NonRec (indName, _) => if indName == key.inductiveName then .SameIndExt else .External

/-- A dependency mode's `BudgetAwareScore` terms, if they are to be trusted: `none` for a mode in
progress or not yet derived, and, in bound mode, for a cycle-dependent one. The read is recorded for
the provenance of the derivation running now. -/
def depBase (memo : Std.HashMap SpecKey MemoEntry) (k : SpecKey) : MetaM (Option BudgetAwareScore) := do
  let provisional ← recordMemoRead memo k
  let bound ← (memoBoundMode.get : IO Bool)
  match memo[k]? with
  | some (.done s) =>
    if provisional && bound then return none
    return some (Score.unwrap InversionAwareScore s.score).base
  -- A mode that failed to derive is known, not unknown: no schedule can use it.
  | some (.failed _) => return some Scorable.worst
  | _ => return none

/-- `BudgetAwareScore`'s step scorer, reading the dependencies through `depBase`, with an unknown
dependency taken at its best (`Total`, no fabrication): a lower bound for whatever it is derived to. -/
def inversionAwareStepScorer : StepScorer InversionAwareScore := fun key memo inputVars step => do
  let s ← inversionAwareStepScorer₀ key memo inputVars step
  let unbounded ← unboundedSteps key memo step
  let guesses ← fundepGuesses key inputVars step
  return { s with base := { s.base with unbounded, guesses } }
where inversionAwareStepScorer₀ : StepScorer InversionAwareScore := fun key memo inputVars step => do
  let isChecker := key.deriveSort == .Checker || key.deriveSort == .Enumerator
  match step with
  | .Unconstrained _ src _ =>
    return { base := { density := .Total, locality := localityOf key src,
                       fabrication := if isChecker then 1 else 0 } }
  | .Match .. => return { base := { density := .Backtracking } }
  | .Check src _ =>
    let varDeps := generatedVarDeps inputVars src
    let inputDeps := if varDeps > 0 then
      (argsOf src |>.flatMap varsInConstructorExpr).filter inputVars.contains |>.length
    else 0
    return { base := { density := .Checking, locality := localityOf key src, varDeps := varDeps,
                       inputCheckDeps := inputDeps } }
  | .SuchThat outputs src _ =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := generatedVarDeps (inputVars.union outputNames) src
    let outputIdxs : List Nat := match src with
      | .NonRec (_, args) => outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
      | _ => []
    let depDensity : Density ← match src with
      | .Rec .. | .MutRec .. => pure .Partial
      | .NonRec (indName, _) =>
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs,
                                  deriveSort := key.deriveSort }
        if depKey == key then pure .Partial
        else pure ((← depBase memo depKey).map (·.density) |>.getD .Total)
    let producingFab : Nat ← match src with
      | .Rec .. | .MutRec .. => pure 0
      | .NonRec (indName, _) =>
        let enumKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs,
                                   deriveSort := .Enumerator }
        -- Fabricated only if the producer invents the value it is asked for, not when it merely
        -- searches internally. Another mode of the same relation counts as recursion, like `.Rec`.
        discard <| depBase memo enumKey  -- recorded as a read, for provenance
        if indName == key.inductiveName then pure 0 else
        pure (match memo[enumKey]? with | some (.done d) => if d.inventsOutput then 1 else 0 | _ => 0)
    return { base := { density := depDensity, fabrication := if isChecker then producingFab else 0,
                       locality := localityOf key src, varDeps := varDeps } }

/-- The state of `InversionAwareScore`'s scorer after a prefix of a schedule: its steps' scores
folded, and what `selectivity` (`BudgetAwareScore`'s: each variable some relation of the schedule
ground-pins to a finite set, produced, but not by a relation pinning it) and `inversionOf` track. -/
structure InversionState where
  steps : InversionAwareScore := {}
  produced : Std.HashSet Name := {}
  producedFinitely : Std.HashSet Name := {}
  finitePinnable : Std.HashSet Name := {}
  fromSelf : Std.HashSet Name := {}
  inversion : Nat := 0
  /-- Variables built from a free draw: drawn by an `Unconstrained` step, or output by another
      relation's mode at a position it builds from one. -/
  drawn : Std.HashSet Name := {}
  /-- The calls of the relation being derived each variable depends on, numbered in order. -/
  origins : Std.HashMap Name (Std.HashSet Nat) := {}
  selfCalls : Nat := 0
  /-- The step that drew each variable in `drawn`, and the draws already charged. -/
  drawnBy : Std.HashMap Name Nat := {}
  chargedDraws : Std.HashSet Nat := {}
  stepNo : Nat := 0
  deriving Inhabited

deriving instance TypeName for InversionState

/-- The state extended by one step. -/
def InversionState.push (key : SpecKey) (memo : Std.HashMap SpecKey MemoEntry) (inputVars : Std.HashSet Name)
    (st : InversionState) (step : ScheduleStep) : MetaM InversionState := do
  let mut st := { st with steps := Scorable.combine st.steps (← inversionAwareStepScorer key memo inputVars step) }
  let src? : Option Source := match step with
    | .SuchThat _ src _ => some src | .Check src _ => some src | _ => none
  -- inversions (see `inversionOf`), before the step's outputs are produced
  if key.deriveSort == .Generator then
    if let some src := src? then
      if let some args := otherModeCall key src then
        -- a position the requested mode takes as input (a type) is one this relation is built to hit
        let roots := (← Specimen.rootModes.get).filter (·.1 == key.inductiveName)
        for p in key.outputIndices do
          if roots.any (fun (_, outs) => !outs.contains p) then continue
          match args[p]? with
          | some (.Unknown v) =>
            if st.produced.contains v && !st.fromSelf.contains v then st := { st with inversion := st.inversion + 1 }
          | _ => pure ()
    if let .Check (.NonRec (relName, args)) _ := step then
      if relName != key.inductiveName then
        if (args.flatMap varsInConstructorExpr).any (fun v => st.produced.contains v && !st.fromSelf.contains v) then
          st := { st with inversion := st.inversion + 1 }
    -- a value built from a free draw handed, as an input, to a call of another relation that is not
    -- total in it: the call has to accept the value, and a mode producing it is the alternative
    if let .SuchThat outputs src _ := step then
      let callee? : Option (List ConstructorExpr × Option SpecKey) := match src with
        | .NonRec (relName, args) =>
          if relName == key.inductiveName then none else
          let outputIdxs := outputs.filterMap fun (n, _) =>
            args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
          some (args, some { inductiveName := relName, outputIndices := outputIdxs,
                             deriveSort := key.deriveSort })
        | .MutRec _ args => some (args, none)
        | .Rec .. => none
      if let some (args, depKey?) := callee? then
        let outNames := outputs.map (·.1)
        let hits := (args.flatMap varsInConstructorExpr).eraseDups.filter fun v =>
          st.drawn.contains v && !outNames.contains v
        if !hits.isEmpty then
          -- an unknown mode is read at its best (total), so a prefix's count bounds its completions
          let total ← match depKey? with
            | some k => pure ((← depBase memo k).map (·.density == .Total) |>.getD true)
            | none => pure false
          if !total then st := { st with inversion := st.inversion + hits.length }
    -- a freely drawn value handed to a call of this relation: the call must hit it, once per draw
    if let .SuchThat outputs src _ := step then
      if isSelfCall key src then
        let outNames := outputs.map (·.1)
        let draws := (argsOf src |>.flatMap varsInConstructorExpr).eraseDups.filterMap fun v =>
          if outNames.contains v then none else st.drawnBy[v]?
        for d in draws.eraseDups do
          unless st.chargedDraws.contains d do
            st := { st with inversion := st.inversion + 1, chargedDraws := st.chargedDraws.insert d }
    -- a refutable match on what a call of this relation built: it is kept only if it fits
    if let .Match _ n p := step then
      if st.fromSelf.contains n then
        if ← refutable p then st := { st with inversion := st.inversion + 1 }
        st := { st with fromSelf := (patNames p).foldl (·.insert ·) st.fromSelf }
    -- a step that can fail, given values two calls of this relation built independently: most pairs
    -- are rejected, where producing the second from the first would not be
    let inNames : List Name := match step with
      | .SuchThat outputs src _ =>
        (argsOf src |>.flatMap varsInConstructorExpr).eraseDups.filter fun v => !outputs.any (·.1 == v)
      | .Check src _ => (argsOf src |>.flatMap varsInConstructorExpr).eraseDups
      | .Match _ n _ => [n]
      | .Unconstrained .. => []
    let canFail : Bool ← match step with
      -- a negated check rejects only what the relation names, so it is not counted
      | .Check _ positive => pure positive
      | .SuchThat outputs src _ => match src with
        | .Rec .. | .MutRec .. => pure true
        | .NonRec (relName, args) =>
          if relName == key.inductiveName then pure true else
          let outputIdxs := outputs.filterMap fun (n, _) =>
            args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
          let k : SpecKey := { inductiveName := relName, outputIndices := outputIdxs, deriveSort := key.deriveSort }
          pure ((← depBase memo k).map (·.density != .Total) |>.getD false)
      | _ => pure false
    let inOrigins := inNames.filterMap fun v => match st.origins[v]? with
      | some o => if o.isEmpty then none else some o
      | none => none
    let sub (a b : Std.HashSet Nat) : Bool := a.toList.all b.contains
    if canFail && inOrigins.any (fun a => inOrigins.any fun b => !sub a b && !sub b a) then
      st := { st with inversion := st.inversion + 1 }
    let mut outOrigin : Std.HashSet Nat := inOrigins.foldl (fun acc o => o.fold (·.insert ·) acc) {}
    let outNames : List Name := match step with
      | .SuchThat outputs _ _ => outputs.map (·.1)
      | .Match _ _ p => patNames p
      | .Unconstrained n _ _ => [n]
      | .Check .. => []
    if let .SuchThat _ src _ := step then
      if isSelfCall key src then
        outOrigin := outOrigin.insert st.selfCalls
        st := { st with selfCalls := st.selfCalls + 1 }
    st := { st with origins := outNames.foldl (fun m n => m.insert n outOrigin) st.origins }
    if let .SuchThat outputs src _ := step then
      if isSelfCall key src then
        st := { st with fromSelf := outputs.foldl (fun s (n, _) => s.insert n) st.fromSelf }
  -- selectivity
  match step with
  | .Unconstrained name _ _ => st := { st with produced := st.produced.insert name, drawn := st.drawn.insert name,
                                               drawnBy := st.drawnBy.insert name st.stepNo }
  | .SuchThat outputs src ps =>
    st := { st with produced := outputs.foldl (fun s (n, _) => s.insert n) st.produced }
    -- outputs another relation's mode builds from a free draw count as drawn
    if key.deriveSort == .Generator then
      if let .NonRec (relName, args) := src then
        if relName != key.inductiveName then
          let idxOf (n : Name) := args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
          let outIdxs := outputs.filterMap fun (n, _) => idxOf n
          let ds := match ps with | .Generator => DeriveSort.Generator | .Enumerator => .Enumerator
          let pk : SpecKey := { inductiveName := relName, outputIndices := outIdxs, deriveSort := ds }
          -- read as `depBase` does: a mode unknown, or provisional in bound mode, invents nothing
          let known := (← depBase memo pk).isSome
          let bad := if known then (match memo[pk]? with | some (.done d) => d.inventedOutputIdxs | _ => []) else []
          for (n, _) in outputs do
            if (idxOf n).any bad.contains then
              st := { st with drawn := st.drawn.insert n, drawnBy := st.drawnBy.insert n st.stepNo }
    if let .NonRec (relName, args) := src then
      let pinned ← finitePinnedArgPositions relName
      for (n, _) in outputs do
        if pinned.any (fun i => match args[i]? with | some (.Unknown v) => v == n | _ => false) then
          st := { st with producedFinitely := st.producedFinitely.insert n }
  | _ => pure ()
  if let some (.NonRec (relName, args)) := src? then
    for i in ← finitePinnedArgPositions relName do
      if let some (.Unknown v) := args[i]? then st := { st with finitePinnable := st.finitePinnable.insert v }
  return { st with stepNo := st.stepNo + 1 }

/-- The score of the schedule the state is of. -/
def InversionState.finish (st : InversionState) : InversionAwareScore :=
  let selectivity := st.finitePinnable.toList.filter
    (fun v => st.produced.contains v && !st.producedFinitely.contains v) |>.length
  { base := { st.steps.base with selectivity := selectivity }, inversion := st.inversion }

def inversionAwareWholeScheduleScorer : ResolvedWholeScheduleScorer := fun key memo inputVars steps => do
  let st ← steps.foldlM (InversionState.push key memo inputVars) {}
  return Score.wrap st.finish

def inversionAwareIncremental : IncrementalScorer where
  init := Dynamic.mk ({} : InversionState)
  push key memo ins d step := do
    return Dynamic.mk (← InversionState.push key memo ins (d.get? InversionState |>.getD {}) step)
  finish d := Score.wrap (d.get? InversionState |>.getD {}).finish

initialize do
  let base := mkScorerBundle `Scoring.InversionAwareScore
    inversionAwareStepScorer (fun steps => steps.foldl Scorable.combine Scorable.empty)
    (fun ctors => match ctors with
      | [] => Scorable.uncoveredPenalty
      | _ => Scorable.bestOf (ctors.map Prod.snd))
    (fun leaves =>
      let s := leaves.foldl Scorable.combine Scorable.empty
      -- The worst leaf's `fabrication`, as in `budgetAwareInductiveAggregator`.
      { s with base := { s.base with fabrication := leaves.foldl (fun m l => max m l.base.fabrication) 0 } })
  registerScoringBundle { base with wholeScheduleScorer := some inversionAwareWholeScheduleScorer,
                                    incrementalScorer := some inversionAwareIncremental,
                                    pruneStrategy := .noPruning,
                                    boundsUnknownModes := true }

end Scoring
