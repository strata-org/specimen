import Specimen.Debug
import Specimen.Schedules
import Specimen.SizeChange
import Specimen.TotalFor

/-!
# Properties of derived modes

A mode property is a fact about each derived mode (a relation at an output pattern, as a generator,
enumerator or checker), computed from the mode's chosen schedules and the properties of the modes
they use. It is stored on the mode's memo entry (`InductiveSchedule.props`), where the scorer,
`DeriveTotal` and the proofs read it. The properties defined here are `finiteness` and `inventsOutput`.
-/

open Lean Meta Schedules

namespace Specimen

/-- A property of derived modes. -/
structure ModeProperty (α : Type) [BEq α] [TypeName α] where
  name : Name
  /-- The value of a mode not known yet, where a cycle's iteration starts: the top for a greatest
      fixpoint, the bottom for a least. -/
  unknown : α
  /-- A mode served by an instance of its own, or whose head is not a relation. -/
  given : SpecKey → MetaM α
  /-- A mode that could not be derived. -/
  failed : α
  /-- A schedule's value, from the values of the modes it uses (`dep`). -/
  sched : (dep : SpecKey → MetaM α) → Schedule → MetaM α
  /-- A mode's value from its constructors'. -/
  ctors : List α → α
  /-- A refinement by the whole mode. -/
  mode : InductiveSchedule → α → MetaM α := fun _ a => pure a

namespace ModeProperty

variable {α : Type} [BEq α] [TypeName α] (P : ModeProperty α)

/-- The modes a step uses, keyed as the memo keys them. -/
def stepDeps (st : ScheduleStep) : List SpecKey :=
  (collectNonRecDeps [st]).filterMap fun d =>
    if d.kind == .relation || d.kind == .checker then
      some { inductiveName := d.inductiveName, outputIndices := d.outputIndices, deriveSort := d.deriveSort }
    else none

/-- The stored value of a mode, if computed. -/
def stored (s : InductiveSchedule) : Option α :=
  (s.props.lookup P.name).bind fun v => v.val.get? α

/-- A mode's value computed from its memo entry, with `dep` giving the values of the modes it uses. -/
def ofEntry (dep : SpecKey → MetaM α) (key : SpecKey) (e? : Option MemoEntry) : MetaM α := do
  unless ← isInductive key.inductiveName do return ← P.given key
  match e? with
  | some (.done s) =>
    if s.alreadyExists then return ← P.given key
    let mut cs : Array α := #[]
    for (_, schedule) in s.baseSchedules ++ s.recSchedules do
      cs := cs.push (← P.sched (fun k => if k == key then pure P.unknown else dep k) schedule)
    P.mode s (P.ctors cs.toList)
  | some (.failed _) => return P.failed
  | _ => return P.unknown

/-- The value of `key`, read from the memo: stored, or the value of a mode not known yet. -/
def read (memo : Std.HashMap SpecKey MemoEntry) (key : SpecKey) : MetaM α := do
  unless ← isInductive key.inductiveName do return ← P.given key
  match memo[key]? with
  | some (.done s) =>
    if s.alreadyExists then return ← P.given key
    return (P.stored s).getD P.unknown
  | some (.failed _) => return P.failed
  | _ => return P.unknown

/-- Store `v` as `key`'s value. -/
def store (memo : IO.Ref (Std.HashMap SpecKey MemoEntry)) (key : SpecKey) (v : α) : IO Unit :=
  memo.modify fun m => match m[key]? with
    | some (.done s) =>
      m.insert key (.done { s with props := (P.name, ⟨Dynamic.mk v⟩) :: s.props.filter (·.1 != P.name) })
    | _ => m

end ModeProperty

/-! ## Finiteness -/

/-- A premise's argument as an expression, if it has no variables. -/
partial def groundExpr? : ConstructorExpr → MetaM (Option Expr)
  | .Ctor n as | .TyCtor n as | .FuncApp n as => do
    let mut es : Array Expr := #[]
    for a in as do
      let some e ← groundExpr? a | return none
      es := es.push e
    -- `mkAppM` fixes the universe levels from the arguments' types; fresh level metavariables left
    -- open here would be rigid inside the instance search (`withNewMCtxDepth`), so `List (α × β)`'s
    -- `DecidableEq` would not be found.
    if es.isEmpty then return some (← mkConstWithFreshMVarLevels n)
    try return some (← mkAppM n es)
    catch _ => return some (mkAppN (← mkConstWithFreshMVarLevels n) es)
  | .Lit l => return some (.lit l)
  | .CSort l => return some (.sort l)
  | _ => return none

/-- `key`'s relation applied to fresh metavariables. Type arguments are set from `siteArgs` where
    those are ground, and instance arguments synthesized once their types are known (so that
    `@LT.lt Nat ?inst a b` finds `Nat.decLt`). -/
private def appAtSite (key : SpecKey) (siteArgs : List ConstructorExpr) :
    MetaM (Expr × Array Expr × List Level) := do
  let info ← getConstInfo key.inductiveName
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut t : Expr := .const key.inductiveName lvls
  let arity := (← getComponentsOfArrowType info.type).size - 1
  let mut args : Array Expr := #[]
  for i in List.range arity do
    let mv ← mkFreshExprMVar (some (← inferType t).bindingDomain!)
    if siteArgs.length == arity then
      if (← whnfD (← inferType mv)).isSort then
        if let some e ← groundExpr? siteArgs[i]! then
          discard <| isDefEq mv e
    if (← isClass? (← instantiateMVars (← inferType mv))).isSome then
      let ty ← instantiateMVars (← inferType mv)
      unless ty.hasExprMVar do
        if let some inst ← synthInstance? ty then discard <| isDefEq mv inst
    args := args.push mv
    t := .app t mv
  return (t, args, lvls)

/-- `cls` (`TotalFor`, `BacktrackGenFor`, `EnumFor`) of the tuple of outputs `is` of `rel` applied to
    `args`. Built by hand so that a universe-polymorphic class's universe is unified with the tuple's,
    which `mkAppM` leaves open. -/
private def classOfOutputs (cls : Name) (rel : Name) (lvls : List Level) (args : Array Expr) (is : List Nat) :
    MetaM Expr := do
  let tys ← is.toArray.mapM fun i => inferType args[i]!
  let mut ty := tys.back!
  for t' in tys.pop.reverse do ty ← mkAppM ``Prod #[t', ty]
  let p ← withLocalDeclD `p ty fun p => do
    let mut a := args
    let mut rest := p
    for k in [:is.length] do
      let v ← if k + 1 < is.length then mkAppM ``Prod.fst #[rest] else pure rest
      a := a.set! is[k]! v
      if k + 1 < is.length then rest ← mkAppM ``Prod.snd #[rest]
    mkLambdaFVars #[p] (mkAppN (.const rel lvls) a)
  let v ← mkFreshLevelMVar
  unless ← isDefEq (← inferType ty) (mkSort (.succ v)) do throwError "not a type"
  let nLvls := (← getConstInfo cls).levelParams.length
  return mkApp2 (.const cls (if nLvls == 0 then [] else [v])) ty p

/-- `hasTotalInstanceAt`'s answers while a cache is in force (set by `derive_mutual` around its search). -/
initialize totalInstanceCache : IO.Ref (Option (Std.HashMap (SpecKey × String) Bool)) ← IO.mkRef none

/-- Whether `key` has a total instance: `Decidable` for a checker, `TotalFor` of its outputs for an
    enumerator. `siteArgs` are a use site's arguments; ground type arguments among them are fixed, so
    that a polymorphic relation's instance needing `DecidableEq α`, say, can be found. -/
def hasTotalInstanceAt (key : SpecKey) (siteArgs : List ConstructorExpr) : MetaM Bool := do
  -- Scoring a schedule asks this per step, per candidate, and instance resolution is the cost. The
  -- search elaborates no command, so the instances in scope are fixed through it.
  let ck := (key, toString (repr siteArgs))
  let cache? ← totalInstanceCache.get
  if let some m := cache? then
    if let some b := m[ck]? then return b
  let r ← match key.deriveSort, key.outputIndices with
    | .Checker, [] => hasClassInstanceAt ``Decidable key siteArgs
    | .Enumerator, _ :: _ => hasClassInstanceAt ``Specimen.TotalFor key siteArgs
    -- a checker has no outputs and an enumerator has some: any other key has no instance of either
    | _, _ => pure false
  totalInstanceCache.modify (·.map (·.insert ck r))
  return r
where
  synthOpaque (ty : Expr) : MetaM Bool := do
    let ty ← instantiateMVars ty
    withNewMCtxDepth do return (← synthInstance? ty).isSome
  /-- Whether `cls` has an instance at `key`'s site: `Decidable` of the premise, for no outputs, or
      `cls` of the tuple of its outputs. -/
  hasClassInstanceAt (cls : Name) (key : SpecKey) (siteArgs : List ConstructorExpr) : MetaM Bool := do
    unless (← getEnv).contains cls do return false
    try
      withNewMCtxDepth do
        let (_, args, lvls) ← appAtSite key siteArgs
        let args ← args.mapM instantiateMVars
        -- The inputs left open become local variables, not metavariables: an instance whose predicate
        -- only unifies with the query's through an open input (`k ≤ n` against `x < ?n`) would make
        -- resolution stuck, not fail, and so hide an instance that applies (`k < n`).
        withOpenInputsAsLocals args key.outputIndices fun args => do
          match key.outputIndices with
          | [] => synthOpaque (← mkAppM cls #[mkAppN (.const key.inductiveName lvls) args])
          | is => synthOpaque (← classOfOutputs cls key.inductiveName lvls args is)
    catch _ => return false
  /-- `k` with each argument that is an unassigned metavariable, other than an output, a fresh
      local variable of its type. -/
  withOpenInputsAsLocals (args : Array Expr) (outs : List Nat) (k : Array Expr → MetaM Bool) :
      MetaM Bool := do
    let rec go (i : Nat) (args : Array Expr) : MetaM Bool := do
      if h : i < args.size then
        let a := args[i]
        if a.isMVar && !outs.contains i then
          withLocalDeclD `input (← instantiateMVars (← inferType a)) fun x => go (i + 1) (args.set i x)
        else go (i + 1) args
      else k args
    termination_by args.size - i
    go 0 args

/-- Whether the premise at `key`'s site, `key`'s outputs constrained by it, has a producer instance of
    the class a Basalt derivation calls for it (`BacktrackGenFor` for a generator, `EnumFor` for an
    enumerator): a hand-written or built-in one (`i < n`'s), or one a `TotalFor` gives. -/
def hasProducerInstanceAt (key : SpecKey) (siteArgs : List ConstructorExpr) : MetaM Bool :=
  match key.deriveSort, key.outputIndices with
  | .Generator, _ :: _ => hasTotalInstanceAt.hasClassInstanceAt (Name.mkStr1 "BacktrackGenFor") key siteArgs
  | .Enumerator, _ :: _ => hasTotalInstanceAt.hasClassInstanceAt (Name.mkStr1 "EnumFor") key siteArgs
  | _, _ => return false

/-- The argument positions of the premise `hyp` at which a generator can draw the variables `vs` from
    the premise's total producer: each variable is itself an argument, and occurs once in the premise.
    Shared by the scoring of a schedule (`DeriveSchedules`) and the emitted draw (`MExp.totalPremise`),
    so that a schedule is scored usable exactly when its draw is emitted. -/
def totalDrawIndices (vs : List Name) (hyp : HypothesisExpr) : Option (List Nat) :=
  vs.mapM fun v =>
    if ((hyp.2.flatMap varsInConstructorExpr).filter (· == v)).length == 1 then hyp.2.idxOf? (.Unknown v)
    else none

/-- Whether the premise `hyp`, searched for `vs`, has a total producer of them: `totalDrawIndices`, and
    a `TotalFor` instance of the tuple of those arguments. -/
def hasTotalDraw (vs : List Name) (hyp : HypothesisExpr) : MetaM Bool := do
  let some is := totalDrawIndices vs hyp | return false
  hasTotalInstanceAt { inductiveName := hyp.1, outputIndices := is.mergeSort (· ≤ ·), deriveSort := .Enumerator } hyp.2

/-- Whether `key` has a total instance at arbitrary arguments. -/
def hasTotalInstance (key : SpecKey) : MetaM Bool := hasTotalInstanceAt key []

/-- `hasTypeParams`'s answers: they depend only on the declaration. -/
initialize hasTypeParamsCache : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- Whether relation `n` has a parameter that is a type. -/
def hasTypeParams (n : Name) : MetaM Bool := do
  if let some b := (← hasTypeParamsCache.get)[n]? then return b
  let info ← getConstInfo n
  let b ← forallTelescopeReducing info.type fun xs _ => xs.anyM fun x => return (← inferType x).isSort
  hasTypeParamsCache.modify (·.insert n b)
  return b

/-- A mode's inputs that are type parameters, for the size-change analysis. -/
def typeArgNames (sched : InductiveSchedule) : MetaM (List Name) := do
  let some (.inductInfo ii) := (← getEnv).find? sched.key.inductiveName | return []
  forallTelescopeReducing ii.type fun xs _ => do
    let mut out := []
    for h : i in [:xs.size] do
      if (← inferType xs[i]).isSort then
        if let some n := sched.argNames[i]? then out := out ++ [n]
    return out

/-- `finiteTypeCard`'s answers. They depend only on the type's declaration, so never go stale. -/
initialize finiteTypeCache : IO.Ref (Std.HashMap Name (Option Nat)) ← IO.mkRef {}

/-- The number of values of the type `n` if it is finite, saturating at 10^12, and `none` if it is not:
    `Bool`, or a non-recursive inductive without parameters or indices whose fields all have finite
    types. -/
partial def finiteTypeCard (n : Name) (visiting : List Name := []) : MetaM (Option Nat) := do
  let cap := 1000000000000
  if n == ``Bool then return some 2
  if let some b := (← finiteTypeCache.get)[n]? then return b
  if visiting.contains n then return none
  let r ← do
    let some (.inductInfo ii) := (← getEnv).find? n | pure none
    if ii.numParams != 0 || ii.numIndices != 0 || ii.isRec || !ii.levelParams.isEmpty then pure none else
    let mut total := 0
    for c in ii.ctors do
      let ci ← getConstInfoCtor c
      let some k ← forallTelescopeReducing ci.type fun xs _ => do
          let mut prod := 1
          for x in xs do
            match ← whnf (← inferType x) with
            | .const m [] =>
              let some k ← finiteTypeCard m (n :: visiting) | return none
              prod := min (prod * k) cap
            | _ => return none
          return some prod
        | return none
      total := min (total + k) cap
    pure (some total)
  finiteTypeCache.modify (·.insert n r)
  return r

/-- Whether the type `n` is finite and small enough to enumerate: at most `specimen.finiteTypeLimit`
    values. Drawing a value of such a type is a finite search; a total worker enumerates the values
    eagerly and proves its completeness over them, so a type with many is better left unbounded. -/
def isFiniteType (n : Name) (_visiting : List Name := []) : MetaM Bool := do
  let some k ← finiteTypeCard n | return false
  return k ≤ specimen.finiteTypeLimit.get (← getOptions)

/-- Whether a mode's searches are finite. -/
structure SearchFinite where
  finite : Bool
  deriving BEq, Repr, Inhabited

deriving instance TypeName for SearchFinite

/-- Whether a step searches `key` at arguments `args` finitely: the mode is finite, or has a total
    instance at the step's types (one that may need `DecidableEq α` of a type argument, say). -/
def siteFinite (dep : SpecKey → MetaM SearchFinite) (key : SpecKey) (args : List ConstructorExpr) :
    MetaM Bool := do
  if (← dep key).finite then return true
  unless ← hasTypeParams key.inductiveName do return false
  let key := if key.deriveSort == .Generator then { key with deriveSort := .Enumerator } else key
  hasTotalInstanceAt key args

private def finiteStep (dep : SpecKey → MetaM SearchFinite) : ScheduleStep → MetaM Bool
  -- a value drawn from a finite type
  | .Unconstrained _ (.NonRec (n, [])) _ => isFiniteType n
  | .Unconstrained .. => pure false
    -- `DeriveTotal` cannot make total a value chosen inside an argument, or a negated recursive check
  | st@(.SuchThat vs (.NonRec (_, args)) _) => do
    if !(vs.all fun (v, _) => args.any fun | .Unknown u => u == v | _ => false) then return false
    (ModeProperty.stepDeps st).allM fun k => siteFinite dep k args
  | st@(.Check (.NonRec (_, args)) _) =>
    (ModeProperty.stepDeps st).allM fun k => siteFinite dep k args
  | .Check (.Rec ..) false | .Check (.MutRec ..) false => pure false
  | _ => pure true

/-- Whether a mode's chosen schedules search only finitely: no constructor draws an unconstrained
    value or uses an infinite mode, and the mode's recursion on itself terminates by size change.
    A greatest fixpoint: a cycle is finite unless something in it is not. -/
def finiteness : ModeProperty SearchFinite where
  name := `finite
  unknown := ⟨true⟩
  -- a check of a non-relation (`k ≤ k'`) uses its `Decidable`; a mode with its own instance is
  -- finite iff that instance is total (a generator's as its enumerator's)
  given k := do
    if k.deriveSort == .Checker && !(← isInductive k.inductiveName) then return ⟨true⟩
    let k := if k.deriveSort == .Generator then { k with deriveSort := .Enumerator } else k
    return ⟨← hasTotalInstance k⟩
  failed := ⟨false⟩
  sched dep schedule := return ⟨← schedule.1.allM (finiteStep dep)⟩
  ctors vs := ⟨vs.all (·.finite)⟩
  mode s v := do
    if !v.finite then return v
    -- a constructor without a schedule makes the mode incomplete, not finite
    if let some (.inductInfo iv) := (← getEnv).find? s.key.inductiveName then
      let scheduled := (s.baseSchedules ++ s.recSchedules).map (·.1)
      unless iv.ctors.all scheduled.contains do return ⟨false⟩
    return ⟨Specimen.SizeChange.selfTerminates (← getEnv) s (← typeArgNames s)⟩

/-- Modes the finiteness fixpoint has found infinite. `BudgetAwareScore.unbounded` is not scored for
    them: it ranks a schedule by whether it allows a total worker, and these have none either way.
    Set only while the fixpoint runs. -/
initialize knownInfinite : IO.Ref (Std.HashSet SpecKey) ← IO.mkRef {}

/-- The modes the running `derive_mutual` was asked for, as (relation, output positions). -/
initialize rootModes : IO.Ref (List (Name × List Nat)) ← IO.mkRef []

/-- Whether a producer can return a value drawn unconstrained, including a value passed
    through a pattern match or supplied by another producer. -/
structure OutputInvention where
  invents : Bool
  deriving BEq, Inhabited

deriving instance TypeName for OutputInvention

def inventsOutput : ModeProperty OutputInvention where
  name := `inventsOutput
  unknown := ⟨false⟩
  given _ := pure ⟨false⟩
  failed := ⟨false⟩
  sched dep schedule := do
    let (steps, sort) := schedule
    let .ProducerSchedule _ outputs := sort | return ⟨false⟩
    let mut invented : Std.HashSet Name := {}
    for st in steps do
      match st with
      | .Unconstrained n _ _ => invented := invented.insert n
      | .Match _ n p =>
        if invented.contains n then
          invented := (varsInPattern p).foldl (·.insert ·) invented
      | .SuchThat vs (.NonRec _) _ =>
        if ← (ModeProperty.stepDeps st).anyM (fun k => return (← dep k).invents) then
          invented := vs.foldl (fun acc (n, _) => acc.insert n) invented
      | _ => pure ()
    return ⟨outputs.any fun o => (varsInConstructorExpr o).any invented.contains⟩
  ctors values := ⟨values.any (·.invents)⟩

/-- Read the last settled output-invention value, including during a refresh. -/
def storedInvention (entry : Option MemoEntry) : Bool :=
  match entry with
  | some (.done s) => ((inventsOutput.stored s).getD ⟨false⟩).invents
  | some (.inProgress props) =>
    ((props.lookup inventsOutput.name).bind (·.val.get? OutputInvention)).any (·.invents)
  | _ => false

/-- Solve output invention over the chosen schedules. Each iteration can only add modes,
    so a cycle with no source of invented values remains at the bottom. -/
def solveInventsOutput (memo : Std.HashMap SpecKey MemoEntry) : MetaM (Std.HashSet SpecKey) := do
  let producers := memo.toList.filter fun (k, e) =>
    k.deriveSort != .Checker && (match e with | .done s => !s.alreadyExists | _ => false)
  let mut inventing : Std.HashSet SpecKey := {}
  repeat
    let size := inventing.size
    for (key, entry) in producers do
      unless inventing.contains key do
        if (← inventsOutput.ofEntry (fun k => pure ⟨inventing.contains k⟩) key (some entry)).invents then
          inventing := inventing.insert key
    if size == inventing.size then return inventing

end Specimen
