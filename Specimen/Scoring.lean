import Specimen.Schedules
import Specimen.Debug
import Specimen.Fundep
import Specimen.ModeProperty
import Lean

/-!
# Modular Scoring Framework

Scores quantify the quality of a derived schedule.  What "better" means is
defined by the active strategy — some rank lower values as better (fewer checks),
others prefer higher values (more density).

The framework is parameterized so that different scoring **strategies** can be
swapped at runtime (via `set_option specimen.scoreType`).

## Key abstractions

- **`Scorable S`** — typeclass for a concrete score type `S`.  Defines how
  scores combine (additive or max-based), compare (`isBetter`), and map to a
  [0,1] badness float for UI coloring.

- **`ScorerBundle`** — a fully type-erased collection of scoring functions,
  built from a concrete `Scorable S` via `mkScorerBundle`.  At runtime only one
  bundle is active; it is resolved by name from the global registry.

- **Scoring layers** (each a function type):
  `StepScorer` → `ScheduleScorer` → `LeafAggregator` → `InductiveAggregator`
  These compose bottom-up: score each schedule step, fold into a per-constructor
  schedule score, aggregate across coverage-trie leaves, then across all leaves
  to produce the final inductive score.

## Built-in strategies

| Name | Key idea |
|------|----------|
| `DefaultScore` | Sum of (checks, length, unconstrained) — original heuristic |
| `WorstLeafScore` | Max (not sum) across leaves — penalizes worst-case paths |
| `DensityScore` | Categorical density (Total/Partial/Backtracking/Checking) from §4 of "Testing Theorems, Fully Automatically" |
-/

namespace Scoring

open Lean Meta Schedules

----------------------------------------------
-- Weight function type and registry
----------------------------------------------

/-- Scale a `[0,1]` badness `Float` to a per-mille `Nat` (0..1000) at elaboration time.
    We bake weight-function arguments in as `Nat` literals rather than `Float`s so the
    emitted weight application reduces in the kernel (`Float` comparisons are opaque
    `@[extern]` primitives and never reduce; `Nat` is GMP-accelerated). The conversion
    runs host-side in the elaborator, so the `Float` never enters the generated term —
    only the resulting `Nat` literal does. The `min/max` clamp is defensive (every
    `Scorable.badness` already returns a value in `[0,1]`), and `Float.toUInt64` maps
    NaN/negatives to 0 and clamps, making this total. -/
def scaleBadness (b : Float) : Nat :=
  (min 1.0 (max 0.0 b) * 1000.0).round.toUInt64.toNat

/-- A weight function computes the runtime frequency weight for a constructor.
    The backtracking combinator picks constructors proportionally to their weights.

    Arguments: (ctorName, outputIndices, deriveSort, scoreBadness, isRec, size, numBase, numRec, numRecCalls).
    - ctorName: the fully qualified name of the constructor (e.g. `List.cons)
    - outputIndices: the output position indices for this derivation
    - deriveSort: whether we are deriving a Generator, Enumerator, Checker, or Theorem
    - scoreBadness: per-constructor quality from the active scorer as a per-mille `Nat`
      in 0..1000 (0 = best, 1000 = worst). Computed at elaboration time from the schedule
      search (via `scaleBadness`) and baked in as a `Nat` literal so the weight application
      reduces in the kernel.
    - isRec: whether this constructor is recursive (has a hypothesis referring back to
      the inductive being derived)
    - size: current generation size parameter (decreases as the generator recurses deeper;
      at size=0, most functions return weight 0 or 1 for recursive ctors to force base cases)
    - numBase/numRec: counts of base vs recursive constructors for this inductive
    - numRecCalls: the number of size-consuming (recursive / same-inductive) calls made in
      this constructor's schedule (e.g. a binary-tree `node` ctor has 2). Computed at
      elaboration time via `Schedules.countSizeConsumingCalls` and baked in as a literal.
      Useful for penalizing constructors that spawn many recursive children (fan-out).

    Returns: a Nat weight. Higher weight = chosen more often.

    **Customization:** Users can define and register their own weight function targeting
    specific constructors in their own file without modifying Specimen. Use the ctorName,
    outputIndices, and deriveSort arguments to override weights for particular constructors
    or modes while falling back to a default for others. See README.md for an example. Use
    `set_option specimen.weightFn "yourFnName" in` to scope it to a specific derivation. -/
abbrev CtorWeightFn := Name → List Nat → DeriveSort → Nat → Bool → Nat → Nat → Nat → Nat → Nat

/-- Ignores score; base=1, recursive=numBase*size/numRec. -/
def defaultCtorWeight (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (_scoreBadness : Nat) (isRec : Bool) (size : Nat) (numBase numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if isRec then
    if size == 0 then 1
    else max 1 (numBase * size / max 1 numRec)
  else 1

/-- Size-proportional weight: base=1, recursive=size+1. Ignores score.
    (This is the strategy used by QuickChick.) -/
def sizeProportionalCtorWeight (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (_scoreBadness : Nat) (isRec : Bool) (size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if isRec then size + 1 else 1

/-- Flat weight: every constructor gets weight 1. Ignores everything. -/
def flatCtorWeight (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat := 1

/-- Score-aware weight: boosts good constructors (low badness) and deprioritizes
    recursive ones. Quality maps to 1–4, recursive ctors get an additional size-based
    penalty so base cases are preferred at small sizes. -/
def scoreAwareCtorWeight (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (scoreBadness : Nat) (isRec : Bool) (size : Nat) (numBase numRec : Nat) (_numRecCalls : Nat) : Nat :=
  let quality := if scoreBadness < 250 then 4
    else if scoreBadness < 500 then 3
    else if scoreBadness < 750 then 2
    else 1
  if isRec then
    if size == 0 then 1
    else max 1 (numBase * size / max 1 numRec) * quality
  else quality

/-- Balanced weight for inductives with many recursive constructors.
    Controls aggregate P(recursive) ≈ size / (size + 4*numBase) by distributing
    size across all recursive ctors (so total rec weight ≈ size * quality).
    Base ctors get a 4x boost so they stay relevant even with many rec branches. -/
def balancedCtorWeight (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (scoreBadness : Nat) (isRec : Bool) (size : Nat) (_numBase numRec : Nat) (_numRecCalls : Nat) : Nat :=
  let quality := if scoreBadness < 250 then 4
    else if scoreBadness < 500 then 3
    else if scoreBadness < 750 then 2
    else 1
  if isRec then
    if size == 0 then 0
    else max 1 (size / max 1 numRec) * quality
  else quality * 4

/-- Quality-only weight: no structural bias, budget splitting handles termination. -/
def qualityCtorWeight (_ctorName : Name) (_outputIndices : List Nat) (_deriveSort : DeriveSort)
    (scoreBadness : Nat) (_isRec : Bool) (_size : Nat) (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  if scoreBadness < 250 then 4
  else if scoreBadness < 500 then 3
  else if scoreBadness < 750 then 2
  else 1

structure WeightFnEntry where
  name : Name
  fn : CtorWeightFn
  leanName : Name

initialize weightFnRegistry : IO.Ref (Array WeightFnEntry) ← IO.mkRef #[]

/-- Register a weight function so it can be selected via `set_option specimen.weightFn`.
    Call this in an `initialize` block in your own file to add custom weight functions. -/
def registerWeightFn (name : Name) (fn : CtorWeightFn) (leanName : Name) : IO Unit :=
  weightFnRegistry.modify (·.push { name, fn, leanName })

initialize registerWeightFn `Scoring.defaultCtorWeight defaultCtorWeight ``defaultCtorWeight
initialize registerWeightFn `Scoring.sizeProportionalCtorWeight sizeProportionalCtorWeight ``sizeProportionalCtorWeight
initialize registerWeightFn `Scoring.flatCtorWeight flatCtorWeight ``flatCtorWeight
initialize registerWeightFn `Scoring.scoreAwareCtorWeight scoreAwareCtorWeight ``scoreAwareCtorWeight
initialize registerWeightFn `Scoring.balancedCtorWeight balancedCtorWeight ``balancedCtorWeight
initialize registerWeightFn `Scoring.qualityCtorWeight qualityCtorWeight ``qualityCtorWeight

----------------------------------------------
-- Weight modifier (transforms the base weight)
----------------------------------------------

/-- A weight modifier transforms the weight computed by the active weight function.
    The first argument is the base weight (already computed by the active `CtorWeightFn`).
    The remaining arguments provide context for targeted overrides.

    Return the final weight. To pass through unchanged, just return `baseWeight`.
    To override for specific constructors, match on `ctorName`. To scale, multiply
    `baseWeight`. The trailing `numRecCalls` argument mirrors `CtorWeightFn`: it is the
    number of size-consuming (recursive / same-inductive) calls in this constructor's
    schedule. -/
abbrev CtorWeightModifier := Nat → Name → List Nat → DeriveSort → Nat → Bool → Nat → Nat → Nat → Nat → Nat

/-- Identity modifier: returns the base weight unchanged. -/
def idWeightModifier (baseWeight : Nat) (_ctorName : Name) (_outputIndices : List Nat)
    (_deriveSort : DeriveSort) (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat)
    (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  baseWeight

structure WeightModifierEntry where
  name : Name
  fn : CtorWeightModifier
  leanName : Name

initialize weightModifierRegistry : IO.Ref (Array WeightModifierEntry) ← IO.mkRef #[]

/-- Register a weight modifier so it can be selected via `set_option specimen.weightModifier`.
    Call this in an `initialize` block in your own file. -/
def registerWeightModifier (name : Name) (fn : CtorWeightModifier) (leanName : Name) : IO Unit :=
  weightModifierRegistry.modify (·.push { name, fn, leanName })

register_option specimen.weightModifier : String := {
  defValue := ""
  descr := "Optional weight modifier applied after the weight function. " ++
    "Receives the computed base weight as first argument. Empty string means no modifier."
}

/-- Get the active weight modifier name from options (empty = none). -/
def getActiveWeightModifierName [Monad m] [MonadOptions m] : m (Option Name) := do
  let s : String := Lean.Option.get (← getOptions) specimen.weightModifier
  if s.isEmpty then return none
  else return some s.toName

private unsafe def resolveWeightModifierImpl (env : Environment) (opts : Options) (name : Name) : CtorWeightModifier :=
  match env.evalConst CtorWeightModifier opts name with
  | .ok fn => fn
  | .error _ => idWeightModifier

@[implemented_by resolveWeightModifierImpl]
private opaque resolveWeightModifier (env : Environment) (opts : Options) (name : Name) : CtorWeightModifier

/-- Resolve the active weight modifier entry, if any.
    Like `getActiveWeightFn`, falls back to environment lookup for same-file definitions. -/
def getActiveWeightModifier : CoreM (Option WeightModifierEntry) := do
  match ← getActiveWeightModifierName with
  | none => return none
  | some name =>
    let entries ← weightModifierRegistry.get
    match entries.find? (·.name == name) with
    | some entry => return some entry
    | none =>
      let env ← getEnv
      if env.contains name then
        let opts ← getOptions
        let fn := resolveWeightModifier env opts name
        return some { name := name, fn := fn, leanName := name }
      else return none

----------------------------------------------
-- Weight function option and resolution
----------------------------------------------

register_option specimen.weightFn : String := {
  defValue := "Scoring.qualityCtorWeight"
  descr := "The weight function used for constructor frequency in derived generators. " ++
    "Use `set_option specimen.weightFn \"yourFnName\" in` to scope to a specific derivation."
}

/-- Get the active weight function name from options. -/
def getActiveWeightFnName [Monad m] [MonadOptions m] : m Name := do
  let s : String := Lean.Option.get (← getOptions) specimen.weightFn
  return s.toName

private unsafe def resolveWeightFnImpl (env : Environment) (opts : Options) (name : Name) : CtorWeightFn :=
  match env.evalConst CtorWeightFn opts name with
  | .ok fn => fn
  | .error _ => balancedCtorWeight

@[implemented_by resolveWeightFnImpl]
private opaque resolveWeightFn (env : Environment) (opts : Options) (name : Name) : CtorWeightFn

/-- Resolve the active weight function entry.
    First checks the registry (for built-in functions registered via `initialize`),
    then falls back to resolving the function from the environment directly (for
    user-defined functions in the same file that haven't been registered yet). -/
def getActiveWeightFn : CoreM WeightFnEntry := do
  let name ← getActiveWeightFnName
  let entries ← weightFnRegistry.get
  match entries.find? (·.name == name) with
  | some entry => return entry
  | none =>
    let env ← getEnv
    if env.contains name then
      let opts ← getOptions
      let fn := resolveWeightFn env opts name
      return { name := name, fn := fn, leanName := name }
    else
      return { name := `Scoring.balancedCtorWeight, fn := balancedCtorWeight, leanName := ``balancedCtorWeight }

----------------------------------------------
-- Core typeclass
----------------------------------------------

/-- Typeclass that defines how scores combine and compare.
    The score type is the index — different types enable different strategies.
    - `empty`: identity for `combine` (a zero-step schedule)
    - `combine`: merge two scores (e.g. sum steps, or take max)
    - `isBetter`: strict ordering used by branch-and-bound
    - `bestOf`: pick the best from a list (for leaf: best covering ctor)
    - `uncoveredPenalty`: score assigned to a leaf with no covering constructor
    - `worst`: initial upper bound for branch-and-bound (must lose to any real score)
    - `badness`: map to [0,1] for HSL color (0 = green/good, 1 = red/bad)

    **Required invariants for correct branch-and-bound pruning:**

    1. **Monotonicity of `combine`**: for all `a b`, `¬ isBetter (combine a b) a`.
       Extending a partial schedule with more steps can never improve its score.
       This ensures pruning an intermediate node (whose children can only be worse)
       never discards the true optimum.
    2. **Transitivity of `isBetter`**: if `isBetter a b` and `isBetter b c` then
       `isBetter a c`. Required for the bound to propagate correctly.
    3. **`worst` is a valid initial bound**: for all reachable `s`, `¬ isBetter worst s`.
       No real schedule should be pruned by the initial bound.
    4. **`empty` is identity**: `combine empty s = s` and `combine s empty = s`.
    5. **`badness` is monotone with `isBetter`**: if `isBetter a b` then
       `badness a ≤ badness b`. Ensures weight functions don't reward worse schedules.

    Invariant (1) is the critical soundness condition. Violations cause the search to
    prune subtrees that contain better-scoring leaves, silently dropping valid schedules.
    The current instances have not been formally verified against these invariants. -/
class Scorable (S : Type) where
  empty : S
  combine : S → S → S
  isBetter : S → S → Bool
  bestOf : List S → S
  uncoveredPenalty : S
  /-- Must be worse than any real schedule under `isBetter`. -/
  worst : S
  badness : S → Float

----------------------------------------------
-- Scorer function types (parameterized by score type)
----------------------------------------------

/-- Scores a single schedule step. Receives:
    - The current spec being derived (inductiveName + outputIndices + deriveSort)
    - The dependency memo (for looking up sub-relation scores)
    - The set of input variables (fixed at schedule start, NOT generated)
    - The step itself -/
abbrev StepScorer (S : Type) := SpecKey → Std.HashMap SpecKey MemoEntry → Std.HashSet Name → ScheduleStep → MetaM S

/-- Combines a list of step scores into a schedule-level score. -/
abbrev ScheduleScorer (S : Type) := List S → S

/-- Given a leaf's covering constructors with their scores, produce the leaf score. -/
abbrev LeafAggregator (S : Type) := List (Name × S) → S

/-- Given all leaf scores, produce the final inductive score. -/
abbrev InductiveAggregator (S : Type) := List S → S

----------------------------------------------
-- Type-erased score (Dynamic wrapper)
----------------------------------------------

-- Score is defined in Utils.lean (imported transitively via Schedules)

----------------------------------------------
-- Resolved scorer functions (operate on Score)
----------------------------------------------

/-- A resolved step scorer that produces type-erased scores. -/
abbrev ResolvedStepScorer := SpecKey → Std.HashMap SpecKey MemoEntry → Std.HashSet Name → ScheduleStep → MetaM Score

/-- A resolved schedule scorer. -/
abbrev ResolvedScheduleScorer := List Score → Score

/-- A resolved leaf aggregator. -/
abbrev ResolvedLeafAggregator := List (Name × Score) → Score

/-- A resolved inductive aggregator. -/
abbrev ResolvedInductiveAggregator := List Score → Score

/-- A resolved whole-schedule scorer that scores an entire schedule at once (for state-tracking scorers). -/
abbrev ResolvedWholeScheduleScorer := SpecKey → Std.HashMap SpecKey MemoEntry → Std.HashSet Name → List ScheduleStep → MetaM Score

/-- A whole-schedule scorer taken one step at a time, for a search that extends schedules step by
step: the state after a prefix, extended by each step appended. Its law is
`finish (← steps.foldlM (push key memo ins) init) = wholeScheduleScorer key memo ins steps`, so a
prefix's state is the parent's extended by the new steps, never rescored. -/
structure IncrementalScorer where
  init : Dynamic
  push : SpecKey → Std.HashMap SpecKey MemoEntry → Std.HashSet Name → Dynamic → ScheduleStep → MetaM Dynamic
  finish : Dynamic → Score

----------------------------------------------
-- Default score type
----------------------------------------------

structure DefaultScore where
  checks : Nat := 0
  length : Nat := 0
  unconstrained : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for DefaultScore

instance : Ord DefaultScore where
  compare a b :=
    match compare a.checks b.checks with
    | .eq => match compare a.length b.length with
      | .eq => compare a.unconstrained b.unconstrained
      | r => r
    | r => r

instance : LT DefaultScore := ltOfOrd

instance : Scorable DefaultScore where
  empty := {}
  combine a b := { checks := a.checks + b.checks, length := a.length + b.length, unconstrained := a.unconstrained + b.unconstrained }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { checks := 1 }
  worst := { checks := 1000, length := 1000, unconstrained := 1000 }
  badness s :=
    if s.length == 0 then 0.0
    else
      let checkRatio := Float.ofNat s.checks / Float.ofNat s.length
      let uncRatio := Float.ofNat s.unconstrained / Float.ofNat s.length
      let lengthPenalty := min 1.0 (Float.ofNat s.length / 12.0)
      min 1.0 (checkRatio * 2.0 + uncRatio * 0.5 + lengthPenalty * 0.3)

----------------------------------------------
-- Wrapping/unwrapping helpers
----------------------------------------------

def Score.wrap [TypeName S] [Repr S] (s : S) : Score :=
  { val := Dynamic.mk s, reprFn := fun d => match d.get? S with | some v => reprStr v | none => "<cast failed>" }

/-- Extract typed score from the Dynamic wrapper. Returns `default` on type mismatch. -/
unsafe def Score.unwrapImpl (S : Type) [Inhabited S] [TypeName S] (score : Score) : S :=
  match score.val.get? S with
  | some v => v
  | none => default

@[implemented_by Score.unwrapImpl]
opaque Score.unwrap (S : Type) [Inhabited S] [TypeName S] (score : Score) : S

instance : Inhabited Score where default := Score.wrap ({} : DefaultScore)

/-- Wrap a typed scorer into a ResolvedStepScorer. -/
def wrapStepScorer [Inhabited S] [TypeName S] [Repr S] (f : StepScorer S) : ResolvedStepScorer :=
  fun key memo inputVars step => return Score.wrap (← f key memo inputVars step)

/-- Wrap a typed schedule scorer into a ResolvedScheduleScorer. -/
def wrapScheduleScorer [Inhabited S] [TypeName S] [Repr S] (f : ScheduleScorer S) : ResolvedScheduleScorer :=
  fun scores => Score.wrap (f (scores.map (Score.unwrap S)))

/-- Wrap a typed leaf aggregator into a ResolvedLeafAggregator. -/
def wrapLeafAggregator [Inhabited S] [TypeName S] [Repr S] (f : LeafAggregator S) : ResolvedLeafAggregator :=
  fun ctors => Score.wrap (f (ctors.map fun (n, s) => (n, Score.unwrap S s)))

/-- Wrap a typed inductive aggregator into a ResolvedInductiveAggregator. -/
def wrapInductiveAggregator [Inhabited S] [TypeName S] [Repr S] (f : InductiveAggregator S) : ResolvedInductiveAggregator :=
  fun scores => Score.wrap (f (scores.map (Score.unwrap S)))

----------------------------------------------
-- Scorer registry
----------------------------------------------

/-- Pruning strategy for the SearchTree. All options use the monadic `searchBestScheduleM`
    path (with on-demand dep derivation). The strategy controls how aggressively branches
    are pruned during exploration.
    - `usePrimary`: prune with this bundle's own stepScorer/scheduleScorer/isBetter.
      Valid when scoring is monotone under variable binding (all built-in strategies).
    - `useAlternate s`: prune with a separate scorer.
    - `noPruning`: explore all branches (no pruning, but still uses monadic path).
    - `legacy`: use the old pure `possibleSchedules` path with structural check-count
      pruning. No on-demand derivation. For backwards compatibility only. -/
inductive PruneStrategy where
  | usePrimary
  | useAlternate (alt : ResolvedStepScorer × ResolvedScheduleScorer × (Score → Score → Bool) × Score)
  | noPruning
  | legacy

/-- A fully resolved scoring bundle: type-erased scorers for steps, schedules,
    leaves, and inductives, plus comparison/display utilities.
    Registered bundles are selected at runtime via `specimen.scoreType` option. -/
structure ScorerBundle where
  scoreTypeName : Name
  stepScorer : ResolvedStepScorer
  scheduleScorer : ResolvedScheduleScorer
  leafAggregator : ResolvedLeafAggregator
  inductiveAggregator : ResolvedInductiveAggregator
  isBetter : Score → Score → Bool
  combineScores : Score → Score → Score
  reprScore : Score → String
  /-- Score of an empty schedule (no steps). Identity for `combineScores`. -/
  emptyScore : Score
  /-- Penalty added to leaf score when no constructor covers it. -/
  penaltyScore : Score
  /-- Absolute worst score — guaranteed worse than any real schedule.
      Used as the initial bound in branch-and-bound search. -/
  worstScore : Score
  /-- Map score to [0,1] for HSL color display (0 = best, 1 = worst). -/
  scoreBadness : Score → Float
  pruneStrategy : PruneStrategy := .usePrimary
  /-- Optional whole-schedule scorer. When present, `searchBestScheduleM` uses
      this instead of `stepScorer` + `scheduleScorer`. Allows tracking state across
      steps (e.g., variable source quality). -/
  wholeScheduleScorer : Option ResolvedWholeScheduleScorer := none
  /-- Optional incremental form of `wholeScheduleScorer` (see `IncrementalScorer`). -/
  incrementalScorer : Option IncrementalScorer := none
  /-- Whether, under `memoBoundMode`, the scorers read a mode not derived yet (or still in progress) at
      its best, so a prefix's score bounds its completions. The prefix explorer prunes only when it does:
      a scorer that reads such a mode as `Partial` would drop an order whose dependencies turn out
      `Total`. -/
  boundsUnknownModes : Bool := false

/-- Build a complete ScorerBundle from typed scorers. -/
def mkScorerBundle [Inhabited S] [TypeName S] [Repr S] [Scorable S]
    (name : Name)
    (step : StepScorer S)
    (schedule : ScheduleScorer S)
    (leaf : LeafAggregator S)
    (inductive_ : InductiveAggregator S) : ScorerBundle :=
  { scoreTypeName := name
    stepScorer := wrapStepScorer step
    scheduleScorer := wrapScheduleScorer schedule
    leafAggregator := wrapLeafAggregator leaf
    inductiveAggregator := wrapInductiveAggregator inductive_
    isBetter := fun a b => Scorable.isBetter (Score.unwrap S a) (Score.unwrap S b)
    combineScores := fun a b => Score.wrap (Scorable.combine (Score.unwrap S a) (Score.unwrap S b))
    reprScore := fun s => reprStr (Score.unwrap S s)
    emptyScore := Score.wrap (Scorable.empty : S)
    penaltyScore := Score.wrap (Scorable.uncoveredPenalty : S)
    worstScore := Score.wrap (Scorable.worst : S)
    scoreBadness := fun s => Scorable.badness (Score.unwrap S s)
    pruneStrategy := .usePrimary }

instance : Inhabited ScorerBundle where
  default := {
    scoreTypeName := `Scoring.DefaultScore
    stepScorer := fun _ _ _ _ => return default
    scheduleScorer := fun _ => default
    leafAggregator := fun _ => default
    inductiveAggregator := fun _ => default
    isBetter := fun _ _ => false
    combineScores := fun a _ => a
    reprScore := fun _ => "<default>"
    emptyScore := default
    penaltyScore := default
    worstScore := default
    scoreBadness := fun _ => 0.0
    pruneStrategy := .noPruning
  }

/-- Whether this bundle uses the monadic searchBestScheduleM path (all except legacy). -/
def ScorerBundle.usesMonadicPath (b : ScorerBundle) : Bool :=
  match b.pruneStrategy with
  | .legacy => false
  | _ => true

initialize scorerBundles : IO.Ref (Array ScorerBundle) ← IO.mkRef #[]

/-- Register a complete scoring bundle for a score type. -/
def registerScoringBundle (bundle : ScorerBundle) : IO Unit :=
  scorerBundles.modify (·.push bundle)

----------------------------------------------
-- Options
----------------------------------------------

register_option specimen.scoreType : String := {
  defValue := "Scoring.BudgetAwareScore"
  descr := "The score type to use for coverage analysis."
}

----------------------------------------------
-- Resolution
----------------------------------------------

/-- Get the active score type from options. -/
def getActiveScoreType [Monad m] [MonadOptions m] : m Name := do
  let s : String := Lean.Option.get (← getOptions) specimen.scoreType
  return s.toName

/-- Resolve the active scoring bundle. -/
def getActiveScorerBundle : MetaM ScorerBundle := do
  let scoreType ← getActiveScoreType
  let bundles ← scorerBundles.get
  match bundles.find? (·.scoreTypeName == scoreType) with
  | some bundle => return bundle
  | none =>
    -- Fall back to first registered bundle
    match bundles[0]? with
    | some bundle => return bundle
    | none => return default

----------------------------------------------
-- Built-in: default strategy (sum of best)
----------------------------------------------

/-- Scores a step by its own shape only, ignoring what its dependencies cost. The result
    is bounded by the constructor's own hypothesis count, making the ordering a purely
    structural heuristic. For dependency-sensitive scoring see `depAwareDefaultStepScorer`. -/
def defaultStepScorer : StepScorer DefaultScore := fun _key _memo _inputVars step => do
  return match step with
    | .Check .. => { checks := 1, length := 1 }
    | .Unconstrained .. => { length := 1, unconstrained := 1 }
    | .SuchThat .. => { length := 1 }
    | .Match .. => { length := 1 }

/-- Sums the step scores of a single schedule. -/
def defaultScheduleScorer : ScheduleScorer DefaultScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

/-- Takes the best-scoring constructor of a coverage leaf; an uncovered leaf is penalised. -/
def defaultLeafAggregator : LeafAggregator DefaultScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

/-- Sums the leaf scores of one inductive. -/
def defaultInductiveAggregator : InductiveAggregator DefaultScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.DefaultScore
  defaultStepScorer defaultScheduleScorer defaultLeafAggregator defaultInductiveAggregator)

/-- Like `defaultStepScorer`, but folds in the whole-schedule score of each step's
    `relation`/`checker` dependencies, so the score reflects sub-relation cost. The metric
    is unbounded: `checks` and `unconstrained` accumulate across the dependency DAG and
    grow with its depth. Select with `specimen.scoreType "Scoring.DepAwareDefaultScore"`. -/
def depAwareDefaultStepScorer : StepScorer DefaultScore := fun _key memo _inputVars step => do
  let baseScore : DefaultScore := match step with
    | .Check .. => { checks := 1, length := 1 }
    | .Unconstrained .. => { length := 1, unconstrained := 1 }
    | .SuchThat .. => { length := 1 }
    | .Match .. => { length := 1 }
  let depCost : DefaultScore :=
    let deps := collectNonRecDeps [step]
    deps.foldl (fun acc dep =>
      if dep.kind == .relation || dep.kind == .checker then
        let depKey : SpecKey := { inductiveName := dep.inductiveName, outputIndices := dep.outputIndices, deriveSort := dep.deriveSort }
        match memo[depKey]? with
        | some (.done depSched) =>
          let ds := Score.unwrap DefaultScore depSched.score
          { checks := acc.checks + ds.checks
            length := acc.length
            unconstrained := acc.unconstrained + ds.unconstrained }
        | _ => acc
      else acc) {}
  return Scorable.combine baseScore depCost

initialize registerScoringBundle (mkScorerBundle `Scoring.DepAwareDefaultScore
  depAwareDefaultStepScorer defaultScheduleScorer defaultLeafAggregator defaultInductiveAggregator)

----------------------------------------------
-- Built-in: worst-leaf strategy
----------------------------------------------

structure WorstLeafScore where
  checks : Nat := 0
  length : Nat := 0
  unconstrained : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for WorstLeafScore

instance : Ord WorstLeafScore where
  compare a b :=
    match compare a.checks b.checks with
    | .eq => match compare a.length b.length with
      | .eq => compare a.unconstrained b.unconstrained
      | r => r
    | r => r

instance : LT WorstLeafScore := ltOfOrd

instance : Scorable WorstLeafScore where
  empty := {}
  combine a b := { checks := max a.checks b.checks, length := max a.length b.length, unconstrained := max a.unconstrained b.unconstrained }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { checks := 1 }
  worst := { checks := 1000, length := 1000, unconstrained := 1000 }
  badness s :=
    if s.length == 0 then 0.0
    else
      let checkRatio := Float.ofNat s.checks / Float.ofNat s.length
      let uncRatio := Float.ofNat s.unconstrained / Float.ofNat s.length
      min 1.0 (checkRatio * 2.0 + uncRatio * 0.5)

def worstLeafStepScorer : StepScorer WorstLeafScore := fun _key _memo _inputVars step => do
  return match step with
  | .Check .. => { checks := 1, length := 1 }
  | .Unconstrained .. => { length := 1, unconstrained := 1 }
  | _ => { length := 1 }

def worstLeafScheduleScorer : ScheduleScorer WorstLeafScore := fun stepScores =>
  stepScores.foldl (fun a b => { checks := a.checks + b.checks, length := a.length + b.length, unconstrained := a.unconstrained + b.unconstrained }) {}

def worstLeafLeafAggregator : LeafAggregator WorstLeafScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def worstLeafInductiveAggregator : InductiveAggregator WorstLeafScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.WorstLeafScore
  worstLeafStepScorer worstLeafScheduleScorer worstLeafLeafAggregator worstLeafInductiveAggregator)

----------------------------------------------
-- Built-in: density analysis (from "Testing Theorems, Fully Automatically")
----------------------------------------------

inductive Density
  | Total
  | Partial
  | Backtracking
  | Checking
  deriving Repr, BEq, Inhabited

namespace Density

def toNat : Density → Nat
  | .Total => 0
  | .Partial => 1
  | .Backtracking => 2
  | .Checking => 3

instance : Ord Density where
  compare a b := compare a.toNat b.toNat

instance : LT Density := ltOfOrd
instance : LE Density := leOfOrd

def max (a b : Density) : Density := if a.toNat ≥ b.toNat then a else b
def min (a b : Density) : Density := if a.toNat ≤ b.toNat then a else b

end Density

/-- Density score. `forChecker` flips the ordering:
    - For generators: lower density is better (Total < Partial < Backtracking < Checking)
    - For checkers/enumerators: higher density is better (Checking < Backtracking < Partial < Total) -/
structure DensityScore where
  density : Density := .Total
  varDeps : Nat := 0
  forChecker : Bool := false
  deriving Repr, BEq, Inhabited

deriving instance TypeName for DensityScore

instance : Ord DensityScore where
  compare a b :=
    let da := if a.forChecker then 3 - a.density.toNat else a.density.toNat
    let db := if b.forChecker then 3 - b.density.toNat else b.density.toNat
    match compare da db with
    | .eq => compare a.varDeps b.varDeps
    | r => r

instance : LT DensityScore := ltOfOrd

instance : Scorable DensityScore where
  empty := {}
  combine a b := { density := Density.max a.density b.density, varDeps := a.varDeps + b.varDeps, forChecker := a.forChecker || b.forChecker }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Partial, varDeps := 0 }
  worst := { density := .Checking, varDeps := 1000 }
  badness s :=
    let rawLevel := s.density.toNat.toFloat / 3.0
    let level := if s.forChecker then 1.0 - rawLevel else rawLevel
    let depPenalty := min 0.2 (s.varDeps.toFloat * 0.05)
    min 1.0 (level + depPenalty)

private def sourceArgs : Source → List ConstructorExpr
  | .NonRec (_, args) => args
  | .Rec _ args => args
  | .MutRec _ args => args

private def countGeneratedVarDeps (inputVars : Std.HashSet Name) (src : Source) : Nat :=
  let args := sourceArgs src
  let allVars := args.flatMap varsInConstructorExpr
  allVars.filter (!inputVars.contains ·) |>.length

/-- Density step scorer (Section 4 of the paper):
    - Unconstrained → Total, 0 deps
    - Check → Checking, #generated-var deps
    - Match → Backtracking, 0 deps
    - SuchThat → dep's density from memo, #generated-var deps
    varDeps counts source args that were generated (not original inputs). -/
def densityStepScorer : StepScorer DensityScore := fun key memo inputVars step => do
  let isChecker := key.deriveSort == .Checker || key.deriveSort == .Enumerator
  return match step with
  | .Unconstrained .. => { density := .Total, varDeps := 0, forChecker := isChecker }
  | .Check src _ => { density := .Checking, varDeps := countGeneratedVarDeps inputVars src, forChecker := isChecker }
  | .Match .. => { density := .Backtracking, varDeps := 0, forChecker := isChecker }
  | .SuchThat outputs src _ =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := countGeneratedVarDeps (inputVars.union outputNames) src
    let depDensity : Density := match src with
      | .Rec .. => .Partial
      | .MutRec .. => .Partial
      | .NonRec (indName, args) =>
        let outputIdxs := outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := key.deriveSort }
        if depKey == key then .Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap DensityScore depSched.score).density
          | _ => .Partial
    { density := depDensity, varDeps := varDeps, forChecker := isChecker }

def densityScheduleScorer : ScheduleScorer DensityScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def densityLeafAggregator : LeafAggregator DensityScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def densityInductiveAggregator : InductiveAggregator DensityScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.DensityScore
  densityStepScorer densityScheduleScorer densityLeafAggregator densityInductiveAggregator)

----------------------------------------------
-- Built-in: uniform density (no checker inversion)
----------------------------------------------

/-- Like DensityScore but without inverting the ordering for checkers/enumerators.
    Lower density is always better regardless of deriveSort. This avoids the
    extra enumerator/checker derivations that the inverted ordering triggers. -/
structure UniformDensityScore where
  density : Density := .Total
  varDeps : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for UniformDensityScore

instance : Ord UniformDensityScore where
  compare a b :=
    match compare a.density.toNat b.density.toNat with
    | .eq => compare a.varDeps b.varDeps
    | r => r

instance : LT UniformDensityScore := ltOfOrd

instance : Scorable UniformDensityScore where
  empty := {}
  combine a b := { density := Density.max a.density b.density, varDeps := a.varDeps + b.varDeps }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Partial, varDeps := 0 }
  worst := { density := .Checking, varDeps := 1000 }
  badness s :=
    let level := s.density.toNat.toFloat / 3.0
    let depPenalty := min 0.2 (s.varDeps.toFloat * 0.05)
    min 1.0 (level + depPenalty)

def uniformDensityStepScorer : StepScorer UniformDensityScore := fun _key memo inputVars step => do
  return match step with
  | .Unconstrained .. => { density := .Total, varDeps := 0 }
  | .Check src _ => { density := .Checking, varDeps := countGeneratedVarDeps inputVars src }
  | .Match .. => { density := .Backtracking, varDeps := 0 }
  | .SuchThat outputs src _ =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := countGeneratedVarDeps (inputVars.union outputNames) src
    let depDensity : Density := match src with
      | .Rec .. => .Partial
      | .MutRec .. => .Partial
      | .NonRec (indName, args) =>
        let outputIdxs := outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := _key.deriveSort }
        if depKey == _key then .Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap UniformDensityScore depSched.score).density
          | _ => .Partial
    { density := depDensity, varDeps := varDeps }

def uniformDensityScheduleScorer : ScheduleScorer UniformDensityScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def uniformDensityLeafAggregator : LeafAggregator UniformDensityScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def uniformDensityInductiveAggregator : InductiveAggregator UniformDensityScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.UniformDensityScore
  uniformDensityStepScorer uniformDensityScheduleScorer uniformDensityLeafAggregator uniformDensityInductiveAggregator)

----------------------------------------------
-- Built-in: graded uniform density (two-axis check severity)
----------------------------------------------

inductive CheckSpeed
  | NotACheck
  | Decidable
  | Moderate
  | Expensive
  | Recursive
  deriving Repr, BEq, Inhabited

namespace CheckSpeed

def toNat : CheckSpeed → Nat
  | .NotACheck => 0
  | .Decidable => 1
  | .Moderate => 2
  | .Expensive => 3
  | .Recursive => 4

instance : Ord CheckSpeed where
  compare a b := compare a.toNat b.toNat

def max (a b : CheckSpeed) : CheckSpeed := if a.toNat ≥ b.toNat then a else b

end CheckSpeed

inductive PassLikelihood
  | Certain
  | Likely
  | Moderate
  | Unlikely
  | Desperate
  deriving Repr, BEq, Inhabited

namespace PassLikelihood

def toNat : PassLikelihood → Nat
  | .Certain => 0
  | .Likely => 1
  | .Moderate => 2
  | .Unlikely => 3
  | .Desperate => 4

instance : Ord PassLikelihood where
  compare a b := compare a.toNat b.toNat

def max (a b : PassLikelihood) : PassLikelihood := if a.toNat ≥ b.toNat then a else b

end PassLikelihood

structure GradedUniformDensityScore where
  density        : Density := .Total
  checkSpeed     : CheckSpeed := .NotACheck
  passLikelihood : PassLikelihood := .Certain
  varDeps        : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for GradedUniformDensityScore

instance : Ord GradedUniformDensityScore where
  compare a b :=
    match compare a.density.toNat b.density.toNat with
    | .eq => match compare a.checkSpeed.toNat b.checkSpeed.toNat with
      | .eq => match compare a.passLikelihood.toNat b.passLikelihood.toNat with
        | .eq => compare a.varDeps b.varDeps
        | r => r
      | r => r
    | r => r

instance : LT GradedUniformDensityScore := ltOfOrd

instance : Scorable GradedUniformDensityScore where
  empty := {}
  combine a b :=
    { density := Density.max a.density b.density
      checkSpeed := CheckSpeed.max a.checkSpeed b.checkSpeed
      passLikelihood := PassLikelihood.max a.passLikelihood b.passLikelihood
      varDeps := a.varDeps + b.varDeps }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Partial, varDeps := 0 }
  worst := { density := .Checking, checkSpeed := .Recursive, passLikelihood := .Desperate, varDeps := 1000 }
  badness s :=
    let varDepPenalty := min 0.05 (s.varDeps.toFloat * 0.01)
    if s.density != .Checking then
      let level := s.density.toNat.toFloat / 4.0
      min 1.0 (level + varDepPenalty)
    else
      let speedVal := match s.checkSpeed with
        | .NotACheck => 0.0 | .Decidable => 0.0 | .Moderate => 0.33
        | .Expensive => 0.66 | .Recursive => 1.0
      let likelVal := match s.passLikelihood with
        | .Certain => 0.0 | .Likely => 0.0 | .Moderate => 0.33
        | .Unlikely => 0.66 | .Desperate => 1.0
      let severity := max speedVal likelVal * 0.7 + min speedVal likelVal * 0.3
      min 1.0 (0.75 + severity * 0.25 + varDepPenalty)

private def estimateTypeCtorCount (indName : Name) : MetaM (Option Nat) := do
  let env ← getEnv
  match env.find? indName with
  | some (.inductInfo val) =>
    let isRecursive ← val.ctors.anyM fun c => do
      let cinfo ← getConstInfo c
      return cinfo.type.find? (fun e => e == .const indName []) |>.isSome
    if isRecursive then return none
    else return some val.ctors.length
  | _ => return none

private def extractEqTypeName : List ConstructorExpr → Option Name
  | [.Ctor n _, _, _] | [.TyCtor n _, _, _] => some n
  | _ => none

private def classifyCheckSpeed (memo : Std.HashMap SpecKey MemoEntry) (key : SpecKey)
    (src : Source) (varDeps : Nat) : CheckSpeed :=
  match src with
  | .Rec .. | .MutRec .. => .Recursive
  | .NonRec (indName, _args) =>
    let depKey : SpecKey := { inductiveName := indName, outputIndices := [], deriveSort := .Checker }
    let depDensity := if depKey == key then Density.Checking
      else match memo[depKey]? with
        | some (.done depSched) => (Score.unwrap GradedUniformDensityScore depSched.score).density
        | _ => .Partial
    let isChecker := key.deriveSort == .Checker || key.deriveSort == .Enumerator
    if isChecker then
      match varDeps with
      | 0 => match depDensity with
        | .Total | .Partial => .Decidable
        | .Backtracking => .Moderate
        | .Checking => .Expensive
      | 1 => match depDensity with
        | .Total | .Partial => .Moderate
        | _ => .Expensive
      | 2 | 3 => .Expensive
      | _ => .Recursive
    else
      match depDensity with
      | .Total | .Partial => .Decidable
      | .Backtracking => .Moderate
      | .Checking => .Expensive

private def classifyPassLikelihood (inputVars : Std.HashSet Name) (key : SpecKey)
    (src : Source) (polarity : Bool) (varDeps : Nat) : MetaM PassLikelihood := do
  if varDeps == 0 then return .Certain
  let isChecker := key.deriveSort == .Checker || key.deriveSort == .Enumerator
  match src with
  | .Rec .. | .MutRec .. =>
    if isChecker then return .Moderate
    else return .Desperate
  | .NonRec (indName, args) =>
    let arity := args.length
    if indName == ``Eq then
      let eqArgs := args.flatMap varsInConstructorExpr
      let genVars := eqArgs.filter (!inputVars.contains ·)
      if genVars.isEmpty then return .Certain
      let ctorCount ← match extractEqTypeName args with
        | some typeName => estimateTypeCtorCount typeName
        | none => pure none
      if polarity then
        match ctorCount with
        | some n => if n ≤ 2 then return .Unlikely else return .Desperate
        | none => return .Desperate
      else
        match ctorCount with
        | some n => if n ≤ 2 then return .Moderate else return .Likely
        | none => return .Likely
    if isChecker then
      return .Certain
    else
      if !polarity && varDeps ≤ 1 then return .Likely
      if varDeps == 1 && arity ≤ 3 then return .Likely
      if varDeps ≤ 3 then return .Moderate
      return .Unlikely

def gradedStepScorer : StepScorer GradedUniformDensityScore := fun key memo inputVars step => do
  match step with
  | .Unconstrained .. => return { density := .Total }
  | .Match .. => return { density := .Backtracking }
  | .Check src polarity =>
    let varDeps := countGeneratedVarDeps inputVars src
    let speed := classifyCheckSpeed memo key src varDeps
    let likelihood ← classifyPassLikelihood inputVars key src polarity varDeps
    return { density := .Checking, checkSpeed := speed, passLikelihood := likelihood, varDeps := varDeps }
  | .SuchThat outputs src prodSort =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := countGeneratedVarDeps (inputVars.union outputNames) src
    let depDensity : Density := match src with
      | .Rec .. => .Partial
      | .MutRec .. => .Partial
      | .NonRec (indName, args) =>
        let outputIdxs := outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depDeriveSort := match prodSort with
          | .Enumerator => DeriveSort.Enumerator
          | .Generator => DeriveSort.Generator
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := depDeriveSort }
        if depKey == key then .Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap GradedUniformDensityScore depSched.score).density
          | _ => .Partial
    return { density := depDensity, varDeps := varDeps }

def gradedScheduleScorer : ScheduleScorer GradedUniformDensityScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def gradedLeafAggregator : LeafAggregator GradedUniformDensityScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def gradedInductiveAggregator : InductiveAggregator GradedUniformDensityScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.GradedUniformDensityScore
  gradedStepScorer gradedScheduleScorer gradedLeafAggregator gradedInductiveAggregator)

----------------------------------------------
-- BoundedGradedScore: refines GradedUniformDensityScore
-- with a Boundedness field that distinguishes finite from
-- potentially-infinite enumeration in SuchThat steps.
----------------------------------------------

inductive Boundedness
  | Finite      -- dep has only base cases (deterministic / bounded enumeration)
  | Bounded     -- dep has rec cases but is structurally decreasing on known input
  | Unbounded   -- dep has rec cases on unknown/generated input (potentially infinite)
  deriving Repr, BEq, Inhabited

namespace Boundedness
def toNat : Boundedness → Nat
  | .Finite => 0
  | .Bounded => 1
  | .Unbounded => 2

def max (a b : Boundedness) : Boundedness :=
  if a.toNat ≥ b.toNat then a else b
end Boundedness

structure BoundedGradedScore where
  density        : Density := .Total
  boundedness    : Boundedness := .Finite
  checkSpeed     : CheckSpeed := .NotACheck
  passLikelihood : PassLikelihood := .Certain
  varDeps        : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for BoundedGradedScore

instance : Ord BoundedGradedScore where
  compare a b :=
    match compare a.density.toNat b.density.toNat with
    | .eq => match compare a.boundedness.toNat b.boundedness.toNat with
      | .eq => match compare a.checkSpeed.toNat b.checkSpeed.toNat with
        | .eq => match compare a.passLikelihood.toNat b.passLikelihood.toNat with
          | .eq => compare a.varDeps b.varDeps
          | r => r
        | r => r
      | r => r
    | r => r

instance : LT BoundedGradedScore := ltOfOrd

instance : Scorable BoundedGradedScore where
  empty := {}
  combine a b :=
    { density := Density.max a.density b.density
      boundedness := Boundedness.max a.boundedness b.boundedness
      checkSpeed := CheckSpeed.max a.checkSpeed b.checkSpeed
      passLikelihood := PassLikelihood.max a.passLikelihood b.passLikelihood
      varDeps := a.varDeps + b.varDeps }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Checking, boundedness := .Unbounded,
                        checkSpeed := .Recursive, passLikelihood := .Desperate, varDeps := 1000 }
  worst := { density := .Checking, boundedness := .Unbounded,
             checkSpeed := .Recursive, passLikelihood := .Desperate, varDeps := 1000 }
  badness s :=
    let d := s.density.toNat.toFloat / 3.0
    let b := s.boundedness.toNat.toFloat / 2.0
    let c := s.checkSpeed.toNat.toFloat / 4.0
    let p := s.passLikelihood.toNat.toFloat / 3.0
    (d * 0.4 + b * 0.2 + c * 0.2 + p * 0.2)

/-- Extract the `Source.Rec` input args from a schedule's steps (the arguments
    passed to the recursive call). Returns `none` if no rec call is found. -/
private def findRecCallInputArgs (steps : List ScheduleStep) : Option (List ConstructorExpr) :=
  steps.findSome? fun step => match step with
    | .SuchThat _ (.Rec _ args) _ => some args
    | .Check (.Rec _ args) _ => some args
    | .Unconstrained _ (.Rec _ args) _ => some args
    | _ => none

/-- Classify whether a dep's recursion is structurally decreasing on an input.
    Inspects the dep's `recSchedules`: if the recursive call passes a different
    variable at an input position (introduced by a Match step = subterm), it's bounded.
    If all inputs are unchanged, it's unbounded. -/
private def classifyBoundednessFromSchedule (depSched : InductiveSchedule) : Boundedness :=
  if depSched.recSchedules.isEmpty then .Finite
  else
    let outputIdxSet := Std.HashSet.ofList depSched.key.outputIndices
    let inputNames := (List.range depSched.argNames.length).zip depSched.argNames |>.filterMap fun (i, name) =>
      if outputIdxSet.contains i then none else some name
    if inputNames.isEmpty then .Unbounded
    else
      let allRecDecrease := depSched.recSchedules.all fun (_, (steps, _)) =>
        match findRecCallInputArgs steps with
        | none => false
        | some recArgs =>
          inputNames.zip recArgs |>.any fun (origName, recArg) =>
            match recArg with
            | .Unknown name => name != origName
            | _ => true
      if allRecDecrease then .Bounded else .Unbounded

def boundedStepScorer : StepScorer BoundedGradedScore := fun key memo inputVars step => do
  match step with
  | .Unconstrained .. => return { density := .Total }
  | .Match .. => return { density := .Backtracking }
  | .Check src polarity =>
    let varDeps := countGeneratedVarDeps inputVars src
    let speed := classifyCheckSpeed memo key src varDeps
    let likelihood ← classifyPassLikelihood inputVars key src polarity varDeps
    return { density := .Checking, checkSpeed := speed, passLikelihood := likelihood, varDeps := varDeps }
  | .SuchThat outputs src prodSort =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := countGeneratedVarDeps (inputVars.union outputNames) src
    let depDensity : Density := match src with
      | .Rec .. => .Partial
      | .MutRec .. => .Partial
      | .NonRec (indName, args) =>
        let outputIdxs := outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depDeriveSort := match prodSort with
          | .Enumerator => DeriveSort.Enumerator
          | .Generator => DeriveSort.Generator
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := depDeriveSort }
        if depKey == key then .Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap BoundedGradedScore depSched.score).density
          | _ => .Partial
    let boundedness := match src with
      | .Rec .. | .MutRec .. => Boundedness.Unbounded
      | .NonRec (indName, args) =>
        let outputIdxs := outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depDeriveSort := match prodSort with
          | .Enumerator => DeriveSort.Enumerator
          | .Generator => DeriveSort.Generator
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := depDeriveSort }
        if depKey == key then .Unbounded
        else match memo[depKey]? with
          | some (.done depSched) => classifyBoundednessFromSchedule depSched
          | _ => .Bounded
    return { density := depDensity, boundedness := boundedness, varDeps := varDeps }

def boundedScheduleScorer : ScheduleScorer BoundedGradedScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def boundedLeafAggregator : LeafAggregator BoundedGradedScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def boundedInductiveAggregator : InductiveAggregator BoundedGradedScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.BoundedGradedScore
  boundedStepScorer boundedScheduleScorer boundedLeafAggregator boundedInductiveAggregator)


----------------------------------------------
-- Built-in: InputAwareGradedScore
-- Like GradedUniformDensityScore but with leaf/inductive aggregation
-- that penalizes checks whose generated variables overlap with inputs
-- (i.e. "generate then verify against input" patterns).
----------------------------------------------

structure InputAwareGradedScore where
  density        : Density := .Total
  checkSpeed     : CheckSpeed := .NotACheck
  passLikelihood : PassLikelihood := .Certain
  varDeps        : Nat := 0
  inputCheckDeps : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for InputAwareGradedScore

instance : Ord InputAwareGradedScore where
  compare a b :=
    match compare a.density.toNat b.density.toNat with
    | .eq => match compare a.inputCheckDeps b.inputCheckDeps with
      | .eq => match compare a.checkSpeed.toNat b.checkSpeed.toNat with
        | .eq => match compare a.passLikelihood.toNat b.passLikelihood.toNat with
          | .eq => compare a.varDeps b.varDeps
          | r => r
        | r => r
      | r => r
    | r => r

instance : LT InputAwareGradedScore := ltOfOrd

instance : Scorable InputAwareGradedScore where
  empty := {}
  combine a b :=
    { density := Density.max a.density b.density
      checkSpeed := CheckSpeed.max a.checkSpeed b.checkSpeed
      passLikelihood := PassLikelihood.max a.passLikelihood b.passLikelihood
      varDeps := a.varDeps + b.varDeps
      inputCheckDeps := a.inputCheckDeps + b.inputCheckDeps }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Partial, varDeps := 0 }
  worst := { density := .Checking, checkSpeed := .Recursive, passLikelihood := .Desperate, varDeps := 1000, inputCheckDeps := 100 }
  badness s :=
    let varDepPenalty := min 0.05 (s.varDeps.toFloat * 0.01)
    let inputPenalty := min 0.3 (s.inputCheckDeps.toFloat * 0.1)
    if s.density != .Checking then
      let level := s.density.toNat.toFloat / 4.0
      min 1.0 (level + varDepPenalty + inputPenalty)
    else
      let speedVal := match s.checkSpeed with
        | .NotACheck => 0.0 | .Decidable => 0.0 | .Moderate => 0.33
        | .Expensive => 0.66 | .Recursive => 1.0
      let likelVal := match s.passLikelihood with
        | .Certain => 0.0 | .Likely => 0.0 | .Moderate => 0.33
        | .Unlikely => 0.66 | .Desperate => 1.0
      let severity := max speedVal likelVal * 0.7 + min speedVal likelVal * 0.3
      min 1.0 (0.75 + severity * 0.25 + varDepPenalty + inputPenalty)

private def countInputCheckDeps (inputVars : Std.HashSet Name) (src : Source) : Nat :=
  let allVars := match src with
    | .NonRec (_, args) => args.flatMap varsInConstructorExpr
    | .Rec _ args => args.flatMap varsInConstructorExpr
    | .MutRec _ args => args.flatMap varsInConstructorExpr
  let inputArgs := allVars.filter inputVars.contains
  inputArgs.length

def inputAwareStepScorer : StepScorer InputAwareGradedScore := fun key memo inputVars step => do
  match step with
  | .Unconstrained .. => return { density := .Total }
  | .Match .. => return { density := .Backtracking }
  | .Check src polarity =>
    let varDeps := countGeneratedVarDeps inputVars src
    let speed := classifyCheckSpeed memo key src varDeps
    let likelihood ← classifyPassLikelihood inputVars key src polarity varDeps
    let inputDeps := if varDeps > 0 then countInputCheckDeps inputVars src else 0
    return { density := .Checking, checkSpeed := speed, passLikelihood := likelihood, varDeps := varDeps, inputCheckDeps := inputDeps }
  | .SuchThat outputs src prodSort =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := countGeneratedVarDeps (inputVars.union outputNames) src
    let depDensity : Density := match src with
      | .Rec .. => .Partial
      | .MutRec .. => .Partial
      | .NonRec (indName, args) =>
        let outputIdxs := outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depDeriveSort := match prodSort with
          | .Enumerator => DeriveSort.Enumerator
          | .Generator => DeriveSort.Generator
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := depDeriveSort }
        if depKey == key then .Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap InputAwareGradedScore depSched.score).density
          | _ => .Partial
    return { density := depDensity, varDeps := varDeps }

def inputAwareScheduleScorer : ScheduleScorer InputAwareGradedScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def inputAwareLeafAggregator : LeafAggregator InputAwareGradedScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def inputAwareInductiveAggregator : InductiveAggregator InputAwareGradedScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize registerScoringBundle (mkScorerBundle `Scoring.InputAwareGradedScore
  inputAwareStepScorer inputAwareScheduleScorer inputAwareLeafAggregator inputAwareInductiveAggregator)

----------------------------------------------
-- Built-in: SourceQualityScore
-- Tracks per-variable source quality across steps.
-- Variables produced by SuchThat carry the dep's density as quality;
-- variables produced by Unconstrained (InstVars) carry maximum penalty.
-- A Check's penalty is the sum of its non-input args' source penalties,
-- scaled by the relation's arity.
----------------------------------------------

inductive VarQuality
  | Input       -- fixed input variable
  | Purposeful  -- produced by SuchThat with a Total/Partial dep
  | Constrained -- produced by SuchThat with a Backtracking/Checking dep
  | Arbitrary   -- produced by Unconstrained (InstVars)
  deriving Repr, BEq, Inhabited

namespace VarQuality
def toNat : VarQuality → Nat
  | .Input => 0
  | .Purposeful => 1
  | .Constrained => 2
  | .Arbitrary => 3

def penalty : VarQuality → Nat
  | .Input => 0
  | .Purposeful => 0
  | .Constrained => 1
  | .Arbitrary => 3
end VarQuality

structure SourceQualityScore where
  density        : Density := .Total
  checkPenalty   : Nat := 0
  checkSpeed     : CheckSpeed := .NotACheck
  varDeps        : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for SourceQualityScore

instance : Ord SourceQualityScore where
  compare a b :=
    match compare a.density.toNat b.density.toNat with
    | .eq => match compare a.checkPenalty b.checkPenalty with
      | .eq => match compare a.checkSpeed.toNat b.checkSpeed.toNat with
        | .eq => compare a.varDeps b.varDeps
        | r => r
      | r => r
    | r => r

instance : LT SourceQualityScore := ltOfOrd

instance : Scorable SourceQualityScore where
  empty := {}
  combine a b :=
    { density := Density.max a.density b.density
      checkPenalty := a.checkPenalty + b.checkPenalty
      checkSpeed := CheckSpeed.max a.checkSpeed b.checkSpeed
      varDeps := a.varDeps + b.varDeps }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Checking, checkPenalty := 100, checkSpeed := .Recursive, varDeps := 1000 }
  worst := { density := .Checking, checkPenalty := 100, checkSpeed := .Recursive, varDeps := 1000 }
  badness s :=
    let d := s.density.toNat.toFloat / 3.0
    let cp := min 1.0 (s.checkPenalty.toFloat / 20.0)
    let c := s.checkSpeed.toNat.toFloat / 4.0
    (d * 0.3 + cp * 0.4 + c * 0.2 + min 0.1 (s.varDeps.toFloat * 0.01))

def sourceQualityWholeScheduleScorer : ResolvedWholeScheduleScorer := fun key memo inputVars steps => do
  let mut varQualities : Std.HashMap Name VarQuality := {}
  for v in inputVars do
    varQualities := varQualities.insert v .Input
  let mut score : SourceQualityScore := {}
  for step in steps do
    match step with
    | .Unconstrained name _src _prodSort =>
      varQualities := varQualities.insert name .Arbitrary
      score := { score with density := Density.max score.density .Total }
    | .SuchThat outputs src prodSort =>
      let depDensity := match src with
        | .Rec .. | .MutRec .. => Density.Partial
        | .NonRec (indName, args) =>
          let outputIdxs := outputs.filterMap fun (n, _) =>
            args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
          let depDeriveSort := match prodSort with
            | .Enumerator => DeriveSort.Enumerator
            | .Generator => DeriveSort.Generator
          let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := depDeriveSort }
          if depKey == key then Density.Partial
          else match memo[depKey]? with
            | some (.done depSched) => (Score.unwrap SourceQualityScore depSched.score).density
            | _ => Density.Partial
      let quality := match depDensity with
        | .Total | .Partial => VarQuality.Purposeful
        | .Backtracking | .Checking => VarQuality.Constrained
      for (name, _) in outputs do
        varQualities := varQualities.insert name quality
      score := { score with density := Density.max score.density depDensity }
    | .Check src _polarity =>
      let args := sourceArgs src
      let allVars := args.flatMap varsInConstructorExpr
      let arity := args.length
      let mut penalty : Nat := 0
      for v in allVars do
        let q := varQualities[v]?.getD .Arbitrary
        penalty := penalty + q.penalty
      let scaledPenalty := penalty * arity
      let varDeps := allVars.filter (!inputVars.contains ·) |>.length
      let speed := classifyCheckSpeed memo key src varDeps
      score := { score with
        density := .Checking
        checkPenalty := score.checkPenalty + scaledPenalty
        checkSpeed := CheckSpeed.max score.checkSpeed speed
        varDeps := score.varDeps + varDeps }
    | .Match .. =>
      score := { score with density := Density.max score.density .Backtracking }
  return Score.wrap score

def sourceQualityStepScorer : StepScorer SourceQualityScore := fun key memo inputVars step => do
  match step with
  | .Unconstrained .. => return { density := .Total }
  | .Match .. => return { density := .Backtracking }
  | .Check src _polarity =>
    let varDeps := countGeneratedVarDeps inputVars src
    let speed := classifyCheckSpeed memo key src varDeps
    return { density := .Checking, checkSpeed := speed, varDeps := varDeps, checkPenalty := varDeps * (sourceArgs src).length }
  | .SuchThat _outputs src prodSort =>
    let depDensity := match src with
      | .Rec .. | .MutRec .. => Density.Partial
      | .NonRec (indName, args) =>
        let outputIdxs := _outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
        let depDeriveSort := match prodSort with
          | .Enumerator => DeriveSort.Enumerator
          | .Generator => DeriveSort.Generator
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := depDeriveSort }
        if depKey == key then Density.Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap SourceQualityScore depSched.score).density
          | _ => Density.Partial
    return { density := depDensity }

def sourceQualityScheduleScorer : ScheduleScorer SourceQualityScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def sourceQualityLeafAggregator : LeafAggregator SourceQualityScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def sourceQualityInductiveAggregator : InductiveAggregator SourceQualityScore := fun leafScores =>
  leafScores.foldl Scorable.combine Scorable.empty

initialize do
  let base := mkScorerBundle `Scoring.SourceQualityScore
    sourceQualityStepScorer sourceQualityScheduleScorer sourceQualityLeafAggregator sourceQualityInductiveAggregator
  registerScoringBundle { base with wholeScheduleScorer := some sourceQualityWholeScheduleScorer }

----------------------------------------------
-- Built-in: BudgetAwareScore
-- Like InputAwareGradedScore but additionally penalizes same-inductive
-- cross-mode calls vs self-recursion. Self-recursion shares the budget
-- (cheap), while calling a different mode of the same relation invokes
-- a separate instance (expensive, may cascade).
----------------------------------------------

/-- Classifies how a recursive/dep call relates to the size budget. -/
inductive CallLocality
  | Internal    -- self/mutual recursion: shares budget
  | SameIndExt -- same inductive, different mode/outputs: separate instance
  | External    -- different inductive entirely
  deriving Repr, BEq, Inhabited

namespace CallLocality

def toNat : CallLocality → Nat
  | .Internal => 0
  | .External => 1
  | .SameIndExt => 2

instance : Ord CallLocality where
  compare a b := compare a.toNat b.toNat

def max (a b : CallLocality) : CallLocality := if a.toNat ≥ b.toNat then a else b

end CallLocality

structure BudgetAwareScore where
  /-- `1` if some step admits no finite search: an unconstrained draw, or a search or check of an
      unbounded mode. Only set under `specimen.emitTotal` (see `unboundedSteps`). Ranked first, so
      a mode gets a total worker whenever some schedule allows one. -/
  unbounded      : Nat := 0
  density        : Density := .Total
  /-- Steps that invent a value for a later check to confirm instead of deriving it. In a
      checker or enumerator an unconstrained (`Total`) producer is such a generate-and-test,
      and over an unbounded domain that search does not terminate. Ranked under `density`
      (which ties at `Checking` for every checker) and above `locality`. -/
  fabrication    : Nat := 0
  /-- Variables produced by an open source (recursion or `Arbitrary`) while a selective
      relation elsewhere in the schedule pins the same variable to a finite set. Distinct
      from `fabrication`: the producer is legitimate, and the constraint appears as another
      relation's output rather than as a check. This is the most-constrained-producer rule. -/
  selectivity    : Nat := 0
  /-- `specimen.fundep`: steps that check a dependent argument (`[specimen_fundep]`) against a
      value an earlier step chose, where the determinants are bound and the step could have read
      it off instead. Such a check accepts only the one value the determinants fix. Ranked above
      `selectivity`. -/
  guesses        : Nat := 0
  /-- Whether a call shares the size budget (`Internal`) or spawns a separate instance. -/
  locality       : CallLocality := .Internal
  /-- Source arguments of a step that were generated earlier rather than being inputs. -/
  varDeps        : Nat := 0
  /-- Checks that verify a generated variable against one of the inputs. -/
  inputCheckDeps : Nat := 0
  deriving Repr, BEq, Inhabited

deriving instance TypeName for BudgetAwareScore

instance : Ord BudgetAwareScore where
  compare a b :=
    -- `selectivity` outranks `density`: it fires only when a variable some relation
    -- ground-pins is produced from a looser source, and there the pinning producer is
    -- also the more terminating one, so density's reward for free production misleads.
    -- `unbounded` outranks both: it decides whether a total worker exists at all.
    (compare a.unbounded b.unbounded).then <|
    (compare a.guesses b.guesses).then <|
    match compare a.selectivity b.selectivity with
    | .eq => match compare a.density.toNat b.density.toNat with
      | .eq => match compare a.fabrication b.fabrication with
        | .eq => match compare a.locality.toNat b.locality.toNat with
          | .eq => match compare a.inputCheckDeps b.inputCheckDeps with
            | .eq => compare a.varDeps b.varDeps
            | r => r
          | r => r
        | r => r
      | r => r
    | r => r

instance : LT BudgetAwareScore := ltOfOrd

instance : Scorable BudgetAwareScore where
  empty := {}
  combine a b :=
    { unbounded := max a.unbounded b.unbounded
      density := Density.max a.density b.density
      fabrication := a.fabrication + b.fabrication
      selectivity := a.selectivity + b.selectivity
      guesses := a.guesses + b.guesses
      locality := CallLocality.max a.locality b.locality
      varDeps := a.varDeps + b.varDeps
      inputCheckDeps := a.inputCheckDeps + b.inputCheckDeps }
  isBetter a b := a < b
  bestOf scores := scores.foldl (fun acc s => if s < acc then s else acc) (scores.headD {})
  uncoveredPenalty := { density := .Partial, varDeps := 0 }
  worst := { unbounded := 1, density := .Checking, fabrication := 100, selectivity := 100, guesses := 100, locality := .SameIndExt, varDeps := 1000, inputCheckDeps := 100 }
  badness s :=
    -- A weighted blend feeding the emitted weight buckets and widget colours; `Ord` above
    -- is what the search orders by. This approximates that order without refining it:
    -- `selectivity` caps at 0.6 while `density` alone reaches 1.0.
    let selectivityPenalty := min 0.6 (s.selectivity.toFloat * 0.6)
    let densityPenalty := s.density.toNat.toFloat / 3.0
    let fabricationPenalty := min 0.3 (s.fabrication.toFloat * 0.15)
    let localityPenalty := match s.locality with
      | .Internal => 0.0
      | .External => 0.05
      | .SameIndExt => 0.2
    let varDepPenalty := min 0.05 (s.varDeps.toFloat * 0.01)
    let inputPenalty := min 0.2 (s.inputCheckDeps.toFloat * 0.1)
    min 1.0 (selectivityPenalty + densityPenalty + fabricationPenalty + localityPenalty + varDepPenalty + inputPenalty)

private def classifyLocality (key : SpecKey) (src : Source) : CallLocality :=
  match src with
  | .Rec .. | .MutRec .. => .Internal
  | .NonRec (indName, _) =>
    if indName == key.inductiveName then .SameIndExt
    else .External

/-- Whether the dependency `depKey`, called at `args`, is unbounded, by the finiteness the deriver
    stored on its memo entry (`Specimen.finiteness`). A mode not derived yet counts as finite, so
    the score stays a lower bound. -/
def unboundedDep (memo : Std.HashMap SpecKey MemoEntry) (depKey : SpecKey)
    (args : List ConstructorExpr) : MetaM Bool := do
  return !(← Specimen.siteFinite (Specimen.finiteness.read memo) depKey args)

/-- A step's contribution to `BudgetAwareScore.unbounded`. Nonzero only under `specimen.emitTotal`,
    for checkers and enumerators, and for generators under `specimen.preferTotal`. -/
def unboundedSteps (key : SpecKey) (memo : Std.HashMap SpecKey MemoEntry)
    (step : ScheduleStep) : MetaM Nat := do
  -- A finite generator gets a total version, which its callers draw from.
  unless (key.deriveSort == .Checker || key.deriveSort == .Enumerator ||
        (key.deriveSort == .Generator && Lean.Option.get (← getOptions) specimen.preferTotal)) &&
      Lean.Option.get (← getOptions) specimen.emitTotal do return 0
  if (← Specimen.knownInfinite.get).contains key then return 0
  match step with
  | .Unconstrained .. => pure 1
  | .SuchThat outputs (.NonRec (indName, args)) ps =>
    let outputIdxs := outputs.filterMap fun (n, _) =>
      args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
    -- Keyed by the step's own sort, as the memo and `ModeProperty.stepDeps` are.
    let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs,
                              deriveSort := match ps with | .Generator => .Generator | .Enumerator => .Enumerator }
    pure (if (← unboundedDep memo depKey args) then 1 else 0)
  | .Check (.NonRec (indName, args)) _ =>
    let depKey : SpecKey := { inductiveName := indName, outputIndices := [], deriveSort := .Checker }
    pure (if (← unboundedDep memo depKey args) then 1 else 0)
  | _ => pure 0

/-- The declared dependencies of a relation (`Fundep.depsOf`), cached. -/
initialize fundepCache : IO.Ref (Std.HashMap Name (List Specimen.Fundep.Dep)) ← IO.mkRef {}

def cachedDeps (rel : Name) : MetaM (List Specimen.Fundep.Dep) := do
  if let some d := (← fundepCache.get)[rel]? then return d
  let d ← try Specimen.Fundep.depsOf rel catch _ => pure []
  fundepCache.modify (·.insert rel d)
  return d

/-- `specimen.fundep`, a generator's step: the number of guesses (`BudgetAwareScore.guesses`). A
    step on a relation with a declared dependency whose determinants are bound (not outputs of the
    step) guesses at each dependent argument that is not an output of the step and has a variable
    that is not an input (an earlier step chose it). An equality `a = id fd_…` that `fundepRewrite`
    added stands for the dependent argument `a`: checking it guesses if `a` has such a variable. -/
def fundepGuesses (key : SpecKey) (inputVars : Std.HashSet Name) (step : ScheduleStep) : MetaM Nat := do
  unless key.deriveSort != .Theorem && specimen.fundep.get (← getOptions) do return 0
  let (src, outs) : Source × List Name := match step with
    | .Check src _ => (src, [])
    | .SuchThat vs src _ => (src, vs.map (·.1))
    | .Unconstrained v src _ => (src, [v])
    | .Match .. => (.NonRec (.anonymous, []), [])
  let .NonRec (rel, args) := src | return 0
  let chosen (a : ConstructorExpr) : Bool :=
    let vs := Schedules.varsInConstructorExpr a
    !(vs.any outs.contains) && vs.any (!inputVars.contains ·)
  let isFd : ConstructorExpr → Bool
    | .FuncApp f [.Unknown v] => f == ``id && (toString v).startsWith "fd_"
    | .FuncApp f [_, .Unknown v] => f == ``id && (toString v).startsWith "fd_"
    | _ => false
  if rel == ``Eq then
    match args with
    | [_, a, b] => return if (isFd b && chosen a) || (isFd a && chosen b) then 1 else 0
    | _ => return 0
  let mut n := 0
  for d in ← cachedDeps rel do
    let detBound := d.determinants.all fun i => match args[i]? with
      | some a => !(Schedules.varsInConstructorExpr a).any outs.contains
      | none => false
    unless detBound do continue
    for j in d.dependents do
      if let some a := args[j]? then
        if chosen a then n := n + 1
  return n

def budgetAwareStepScorer : StepScorer BudgetAwareScore := fun key memo inputVars step => do
  let s ← budgetAwareStepScorer₀ key memo inputVars step
  let unbounded ← unboundedSteps key memo step
  let guesses ← fundepGuesses key inputVars step
  return { s with unbounded, guesses }

where budgetAwareStepScorer₀ : StepScorer BudgetAwareScore := fun key memo inputVars step => do
  -- Checkers/enumerators verify a (mostly) fixed proposition, so any value they
  -- produce via an unconstrained/`Total` producer is fabricated and must be
  -- confirmed downstream — a generate-and-test. Flag those as `fabrication`.
  let isChecker := key.deriveSort == .Checker || key.deriveSort == .Enumerator
  match step with
  | .Unconstrained _ src _ =>
    return { density := .Total, locality := classifyLocality key src,
             fabrication := if isChecker then 1 else 0 }
  | .Match .. => return { density := .Backtracking }
  | .Check src _ =>
    let varDeps := countGeneratedVarDeps inputVars src
    let inputDeps := if varDeps > 0 then
      let allVars := match src with
        | .NonRec (_, args) | .Rec _ args | .MutRec _ args => args.flatMap varsInConstructorExpr
      allVars.filter inputVars.contains |>.length
    else 0
    return { density := .Checking, locality := classifyLocality key src, varDeps := varDeps, inputCheckDeps := inputDeps }
  | .SuchThat outputs src _ =>
    let outputNames := Std.HashSet.ofList (outputs.map (·.1))
    let varDeps := countGeneratedVarDeps (inputVars.union outputNames) src
    let outputIdxs : List Nat := match src with
      | .NonRec (_, args) => outputs.filterMap fun (n, _) =>
          args.findIdx? fun a => match a with | .Unknown v => v == n | _ => false
      | _ => []
    let depDensity : Density := match src with
      | .Rec .. | .MutRec .. => .Partial
      | .NonRec (indName, _) =>
        let depKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := key.deriveSort }
        if depKey == key then .Partial
        else match memo[depKey]? with
          | some (.done depSched) => (Score.unwrap BudgetAwareScore depSched.score).density
          | _ => .Partial
    -- Fabrication propagation. Producing an output via a sub-relation and then
    -- confirming it downstream is a generate-and-test; over a recursive/unbounded
    -- domain that search is unbounded. We detect it by reading the *producer*
    -- (enumerator) mode's own `fabrication` count rather than proxying via
    -- `density == .Total`: a fabricator like `HasAttrInRecord ∃ a` fabricates one
    -- output (the record type) yet also runs checks, so its aggregate density is
    -- `.Checking`, not `.Total` — the density proxy misses it, but its
    -- `fabrication` field is already nonzero. Look this up in `.Enumerator` mode
    -- (the parent's `deriveSort` would query a non-producing key). `.Rec/.MutRec`
    -- self-calls are legitimate recursion, not fabrication.
    let producingFab : Nat := match src with
      | .Rec .. | .MutRec .. => 0
      | .NonRec (indName, _) =>
        let enumKey : SpecKey := { inductiveName := indName, outputIndices := outputIdxs, deriveSort := .Enumerator }
        match memo[enumKey]? with
        -- Fabricated if the producer invents the value it is asked for. Another mode of the same
        -- relation counts as recursion, like `.Rec`.
        | some (.done s) => if s.inventsOutput && indName != key.inductiveName then 1 else 0
        | _ => 0
    let fabrication := if isChecker then producingFab else 0
    return { density := depDensity, fabrication := fabrication, locality := classifyLocality key src, varDeps := varDeps }

def budgetAwareScheduleScorer : ScheduleScorer BudgetAwareScore := fun stepScores =>
  stepScores.foldl Scorable.combine Scorable.empty

def budgetAwareLeafAggregator : LeafAggregator BudgetAwareScore := fun ctors =>
  match ctors with
  | [] => Scorable.uncoveredPenalty
  | _ => Scorable.bestOf (ctors.map Prod.snd)

def budgetAwareInductiveAggregator : InductiveAggregator BudgetAwareScore := fun leafScores =>
  let s := leafScores.foldl Scorable.combine Scorable.empty
  -- Take the worst leaf's `fabrication`, as for `density`, rather than the sum: callers only need
  -- to know whether producing from the mode is generate-and-test, and a sum over a large mode's
  -- rules would outweigh a producer that fabricates the very value asked for.
  { s with fabrication := leafScores.foldl (fun m l => max m l.fabrication) 0 }

/-- Cache of finite-pinned argument positions per relation, keyed by name only. Process-wide
    and not invalidated on environment change, so editing a relation's constructors within
    one language-server session leaves a stale entry until the process restarts. -/
initialize budgetFinitePinCache : IO.Ref (Std.HashMap Name (List Nat)) ← IO.mkRef {}

/-- Argument positions a relation pins to a *finite* set: those whose term is ground (no
    free variables) in the conclusion of every constructor, so only literals appear there.
    Any analysis failure falls back to `[]`, which merely disables the penalty. -/
def finitePinnedArgPositions (relName : Name) : MetaM (List Nat) := do
  if let some cached := (← budgetFinitePinCache.get)[relName]? then
    return cached
  let result : List Nat ← try
    match (← getEnv).find? relName with
    | some (.inductInfo ind) =>
      let mut acc : Option (Array Bool) := none
      for ctorName in ind.ctors do
        let ci ← getConstInfo ctorName
        let grounds : Array Bool ← forallTelescopeReducing ci.type fun _ concl => do
          let (_, args) ← exprToHypothesisExpr ctorName concl
          pure ((args.map (fun a => (varsInConstructorExpr a).isEmpty)).toArray)
        acc := some (match acc with
          | none => grounds
          | some prev =>
            let n := min prev.size grounds.size
            ((List.range n).map (fun i => prev[i]! && grounds[i]!)).toArray)
      pure (match acc with
        | none => ([] : List Nat)
        | some arr => (List.range arr.size).filter (fun i => arr[i]!))
    | _ => pure ([] : List Nat)
  catch _ => pure ([] : List Nat)
  budgetFinitePinCache.modify (·.insert relName result)
  return result

/-- Whole-schedule scorer for `BudgetAwareScore`. Computes the per-step terms
    exactly as `budgetAwareStepScorer`/`budgetAwareScheduleScorer`, then adds the
    cross-step `selectivity` term: a variable produced by an *open* source
    (recursion or `Arbitrary`) is penalized once for each ground-pinned argument
    position of a `NonRec` relation elsewhere in the schedule that holds it —
    i.e. it was produced freely when a finite-domain relation constrains it, so it
    should have been produced from that relation instead. -/
def budgetAwareWholeScheduleScorer : ResolvedWholeScheduleScorer := fun key memo inputVars steps => do
  let stepScores ← steps.mapM fun step => budgetAwareStepScorer key memo inputVars step
  let base : BudgetAwareScore := stepScores.foldl Scorable.combine Scorable.empty
  -- Which variables this schedule produces, and which are produced *finitely*
  -- (an output of a `NonRec` relation that ground-pins that output's position).
  let mut allProduced : Std.HashSet Name := {}
  let mut producedFinitely : Std.HashSet Name := {}
  for step in steps do
    match step with
    | .Unconstrained name _ _ => allProduced := allProduced.insert name
    | .SuchThat outputs src _ =>
      for (n, _) in outputs do allProduced := allProduced.insert n
      match src with
      | .NonRec (relName, args) =>
        let pinned ← finitePinnedArgPositions relName
        for (n, _) in outputs do
          if pinned.any (fun i => match args[i]? with | some (.Unknown v) => v == n | _ => false) then
            producedFinitely := producedFinitely.insert n
      | _ => pure ()
    | _ => pure ()
  -- Variables that *some* `NonRec` relation ground-pins (⇒ finitely producible).
  let mut finitePinnable : Std.HashSet Name := {}
  for step in steps do
    let srcOpt : Option Source := match step with
      | .SuchThat _ src _ => some src | .Check src _ => some src | _ => none
    match srcOpt with
    | some (.NonRec (relName, args)) =>
      let pinned ← finitePinnedArgPositions relName
      for i in pinned do
        match args[i]? with
        | some (.Unknown v) => finitePinnable := finitePinnable.insert v
        | _ => pure ()
    | _ => pure ()
  -- Regret: a produced, finitely-producible variable that was *not* produced finitely.
  let mut selectivity : Nat := 0
  for v in finitePinnable.toList do
    if allProduced.contains v && !producedFinitely.contains v then
      selectivity := selectivity + 1
  return Score.wrap { base with selectivity := selectivity }

initialize do
  let base := mkScorerBundle `Scoring.BudgetAwareScore
    budgetAwareStepScorer budgetAwareScheduleScorer budgetAwareLeafAggregator budgetAwareInductiveAggregator
  registerScoringBundle { base with wholeScheduleScorer := some budgetAwareWholeScheduleScorer }

end Scoring
