import Specimen.Debug
import Specimen.MExp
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
    return some (mkAppN (← mkConstWithFreshMVarLevels n) es)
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

/-- `TotalFor` of the tuple of outputs `is` of `rel` applied to `args`. Built by hand so that its
    universe is unified with the tuple's, which `mkAppM` leaves open. -/
private def totalForOutputs (rel : Name) (lvls : List Level) (args : Array Expr) (is : List Nat) :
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
  return mkApp2 (.const ``Specimen.TotalFor [v]) ty p

/-- Whether `key` has a total instance: `Decidable` for a checker, `TotalFor` of its outputs for an
    enumerator. `siteArgs` are a use site's arguments; ground type arguments among them are fixed, so
    that a polymorphic relation's instance needing `DecidableEq α`, say, can be found. -/
def hasTotalInstanceAt (key : SpecKey) (siteArgs : List ConstructorExpr) : MetaM Bool := do
  let synthOpaque (ty : Expr) : MetaM Bool := do
    let ty ← instantiateMVars ty
    withNewMCtxDepth do return (← synthInstance? ty).isSome
  try
    withNewMCtxDepth do
      let (t, args, lvls) ← appAtSite key siteArgs
      match key.deriveSort, key.outputIndices with
      | .Checker, [] => synthOpaque (← mkAppM ``Decidable #[t])
      | .Enumerator, is@(_ :: _) => synthOpaque (← totalForOutputs key.inductiveName lvls args is)
      | _, _ => return false
  catch _ => return false

/-- Whether `key` has a total instance at arbitrary arguments. -/
def hasTotalInstance (key : SpecKey) : MetaM Bool := hasTotalInstanceAt key []

/-- Whether relation `n` has a parameter that is a type. -/
def hasTypeParams (n : Name) : MetaM Bool := do
  let info ← getConstInfo n
  forallTelescopeReducing info.type fun xs _ => xs.anyM fun x => return (← inferType x).isSort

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
          invented := (MExp.patternVars p).foldl (·.insert ·) invented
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
