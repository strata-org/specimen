import Specimen.MExp
import Specimen.Schedules
import Specimen.Debug
import Specimen.TotalFor
import Specimen.SizeChange
import Specimen.ModeProperty
import Specimen.TotalTactic
import Specimen.Scoring
import Lean.Elab.Command
import Specimen.WorkerRegistry

/-!
# Total checkers and enumerators

Under `specimen.emitTotal`, a derived checker or enumerator whose schedules only match on bound
variables, check decidable premises, search total producers, and call workers of its own block on
smaller inputs also gets a total worker: no fuel and no size, its termination checked by Lean.

* A checker `W` gets `W.dec : inputs → Bool`, the law `W.dec_iff : W.dec ins = true ↔ R ins`, and a
  `Decidable` instance.
* An enumerator `W` gets `W.run`, a program at any monad (`Specimen.TotalFor`), the law
  `W.run_holds : Holds (W.run ins) Q ↔ ∃ o, R ins o ∧ Q o`, and a `TotalFor` instance.

The body is a decision tree over the relation's constructors (`build`): the rules' leading input
matches joined, a rule at each leaf, the rules under a node a balanced `||` (`Total.orElseW` for an
enumerator). The termination measure is found beforehand by size-change analysis (`SizeChange`), so
Lean only checks it.

The laws are proved by scripts read off the tree rather than by the workers' functional induction,
since `mutual_induct` is ill-formed for structural blocks with calls under a non-tail `match`
(lean4#16567). A block's commands are elaborated together; if any fails, the state is restored and
the block keeps only its fuelled workers.

**Which worker runs.** A total worker is a second program next to the fuelled one, not a replacement.
A derived checker's `DecOpt` instance runs the fuelled worker, unless `specimen.preferTotal` is set (see
there): as without `specimen.emitTotal`, its answers, and the soundness laws proved of it (`W.checkSound`),
are about that worker, so a checker's verdicts do not change with `specimen.emitTotal` alone. The total
worker is what `decide` (`Decidable`) and `TotalFor` (an enumerator's `run`, `TotalFor.all`) use. So a mode
with both can answer "inconclusive" through `DecOpt` where `decide` is exact. Under `specimen.preferTotal`
a checker with a total worker has a `DecOpt` instance that runs it instead, never inconclusive, with
the laws stated of it (`DecOpt.ofTotal`).
-/

open Lean Meta Elab Term Command

namespace Specimen.DeriveTotal

open Schedules MExp SizeChange

/-- The total worker of the fuelled worker `w`, and its law: `w.dec` for a checker, `w.run` (a
    `TotalFor` program, at any monad) for an enumerator. -/
def totalName (w : Name) (enum : Bool) : Name := if enum then w ++ `run else w ++ `dec
def lawName (w : Name) (enum : Bool) : Name := if enum then w ++ `run_holds else w ++ `dec_iff
/-- The law's two directions: `mp` by recursion on the inputs, `mpr` on the derivation. -/
def mpName (w : Name) (enum : Bool) : Name := if enum then w ++ `run_mp else w ++ `dec_mp
def mprName (w : Name) (enum : Bool) : Name := if enum then w ++ `run_mpr else w ++ `dec_mpr

/-- An enumerator's monad, its binder's name. -/
def monadId : Ident := mkIdent `Gₘ

/-- The binders of an enumerator's monad, on its outputs' universe `l`:
    `{Gₘ : Type l → Type l} [Monad Gₘ] [Fail Gₘ] [Backtrack Gₘ]`, and (its laws) `[LawfulHolds Gₘ]`. -/
def monadBinders (lawful : Bool) (l : Level) : TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let g := monadId
  let l : TSyntax `level := l.quote 0 true (fun _ => none)
  let bs := #[← `(Lean.Parser.Term.bracketedBinderF| {$g : Type $l → Type $l}),
    ← `(Lean.Parser.Term.bracketedBinderF| [Monad $g]),
    ← `(Lean.Parser.Term.bracketedBinderF| [Specimen.Fail $g]),
    ← `(Lean.Parser.Term.bracketedBinderF| [Specimen.Backtrack $g])]
  if lawful then return bs.push (← `(Lean.Parser.Term.bracketedBinderF| [Specimen.LawfulHolds $g]))
  return bs

/-- A constructor's schedule: its steps, their calls named by worker, and (an enumerator's) the
    outputs its conclusion produces. -/
structure Rule where
  ctor : Name
  steps : List ScheduleStep
  outs : List ConstructorExpr
  deriving Inhabited

/-- A checker or enumerator of a block, as the total worker reads it. -/
structure Member where
  key : SpecKey
  /-- The fuelled worker's name; its calls name the block's other workers this way. -/
  worker : Name
  enum : Bool
  /-- The schedule's names for the relation's arguments, its inputs, and its outputs with their types. -/
  args : List Name
  inputs : List Name
  outputs : List (Name × Term)
  /-- The inputs' binders, and whether each input's type is recursive (structural recursion on it
      is possible). -/
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  recInputs : List Bool
  /-- The inputs that are type parameters. -/
  types : List Name
  /-- Each constructor's schedule, in the relation's constructor order. -/
  rules : List Rule
  /-- An enumerator's outputs' universe (`Type l`), its program's monad's. -/
  outLevel : Level := Level.zero
  /-- Each rule's weight in an enumerator's program (`ruleWeights`), in `rules`' order. -/
  weights : Array Nat := #[]
  deriving Inhabited

/-- Why `step` keeps its worker fuelled, if it does. `block` is the workers that may get total ones,
    each with whether it is an enumerator. -/
def unsupported (block : List (Name × Bool)) (finite : List Name := []) : ScheduleStep → Option String
  | .Match .. | .Check (.NonRec _) _ => none
  | .Check (.Rec f _) true | .Check (.MutRec f _) true =>
    if block.contains (f, false) then none else some s!"calls {f}, which has no total worker"
  | .Check _ false => some "a negated recursive check"
  | .SuchThat _ (.Rec f _) _ | .SuchThat _ (.MutRec f _) _ =>
    if block.contains (f, true) then none else some s!"searches with {f}, which has no total worker"
  | .SuchThat vs (.NonRec (_, args)) _ =>
    if vs.all fun (v, _) => args.any fun | .Unknown u => u == v | _ => false then none
    else some s!"chooses {vs.map (·.1)} inside an argument"
  | .Unconstrained v (.NonRec (n, [])) _ =>
    if finite.contains n then none else some s!"chooses {v}"
  | .Unconstrained v .. => some s!"chooses {v}"

open SizeChange in
/-- The block's calls as call matrices (`SizeChange`): entry `(i, j)` from the caller's input `i` to
    the callee's argument `j`, by `argOrigin`. -/
def blockCalls (env : Environment) (ms : Array Member) (depth : Nat)
    (sums : Name → List SizeSummary.Fact := fun _ => []) : List Call := Id.run do
  let idx (w : Name) : Option Nat := ms.findIdx? (·.worker == w)
  let mut out : List Call := []
  for h : f in [:ms.size] do
    let m := ms[f]
    for r in m.rules do
      for (g, args) in ruleCalls env m.inputs m.types r.steps sums do
        let some gi := idx g | continue
        let cols := ms[gi]!.inputs.length
        let mut mat : Array (Array (Option Entry)) :=
          Array.replicate m.inputs.length (Array.replicate cols none)
        for (os, j) in args.zipIdx do
          for (i, d, ident) in os do
            if i < m.inputs.length && j < cols then
              let e : Entry := { weight := cap depth d, ident }
              mat := mat.set! i (mat[i]!.set! j (some (match mat[i]![j]! with
                | some e' => e'.best e
                | none => e)))
        out := { caller := f, callee := gi, m := mat } :: out
  return out.reverse

def ctorTerm (e : ConstructorExpr) : TermElabM Term := do
  let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allExplicit e) .Checker).run #[]
  return stx

def hypTerm : HypothesisExpr → TermElabM Term
  | (``Eq, [a, b]) => do `($(← ctorTerm a) = $(← ctorTerm b))
  | (n, args) => do
    let as ← args.toArray.mapM ctorTerm
    `(@$(mkIdent n) $as*)

/-- `fun (v : T) … => body` over a search's variables. -/
def lams (vs : List (Name × Option ConstructorExpr)) (body : Term) : TermElabM Term := do
  let mut t := body
  for (v, ty) in vs.reverse do
    t ← match ty with
      | some ty => do `(fun ($(mkIdent v) : $(← ctorTerm ty)) => $t)
      | none => `(fun $(mkIdent v):ident => $t)
  return t

/-! ### Renaming, for joining the rules' matches -/

partial def renCE (σ : Name → Name) : ConstructorExpr → ConstructorExpr
  | .Unknown u => .Unknown (σ u)
  | .Ctor c args => .Ctor c (args.map (renCE σ))
  | .TyCtor c args => .TyCtor c (args.map (renCE σ))
  | .FuncApp f args => .FuncApp f (args.map (renCE σ))
  | e => e

partial def renPat (σ : Name → Name) : Pattern → Pattern
  | .UnknownPattern u => .UnknownPattern (σ u)
  | .CtorPattern c args => .CtorPattern c (args.map (renPat σ))
  | p => p

def renSrc (σ : Name → Name) : Source → Source
  | .NonRec (n, args) => .NonRec (n, args.map (renCE σ))
  | .Rec f args => .Rec f (args.map (renCE σ))
  | .MutRec f args => .MutRec f (args.map (renCE σ))

def renStep (σ : Name → Name) : ScheduleStep → ScheduleStep
  | .Match e s p => .Match e (σ s) (renPat σ p)
  | .Check src pol => .Check (renSrc σ src) pol
  | .SuchThat vs src ps => .SuchThat (vs.map fun (v, t) => (σ v, t.map (renCE σ))) (renSrc σ src) ps
  | .Unconstrained v src ps => .Unconstrained (σ v) (renSrc σ src) ps

/-- The variables a rule's steps bind. -/
def boundVars (env : Environment) (steps : List ScheduleStep) : List Name :=
  steps.flatMap fun
    | .Match _ _ p => (patDepths env p 0).map (·.1)
    | .SuchThat vs _ _ => vs.map (·.1)
    | .Unconstrained v _ _ => [v]
    | _ => []

/-- The rule `i` with the variables it binds renamed apart from every other rule's. -/
def freshen (env : Environment) (i : Nat) (r : Rule) : Rule :=
  let bound := boundVars env r.steps
  let σ (n : Name) : Name := if bound.contains n then n.appendAfter s!"_r{i}" else n
  { r with steps := r.steps.map (renStep σ), outs := r.outs.map (renCE σ) }

/-- `q`'s variables as `p`'s, if the two patterns agree but for their variables' names. -/
partial def alpha (env : Environment) : Pattern → Pattern → Option (List (Name × Name))
  | .UnknownPattern a, .UnknownPattern b =>
    if env.isConstructor a || env.isConstructor b then (if a == b then some [] else none)
    else some [(b, a)]
  | .CtorPattern c as, .CtorPattern d bs =>
    if c == d && as.length == bs.length then
      (as.zip bs).foldlM (fun acc (x, y) => (acc ++ ·) <$> alpha env x y) []
    else none
  | .LitPattern l, .LitPattern m => if l == m then some [] else none
  | _, _ => none

/-- Whether no value matches both patterns. -/
partial def disjoint (env : Environment) : Pattern → Pattern → Bool
  | .CtorPattern c as, .CtorPattern d bs => c != d || (as.zip bs).any fun (x, y) => disjoint env x y
  | .LitPattern l, .LitPattern m => l != m
  | .UnknownPattern a, .UnknownPattern b => env.isConstructor a && env.isConstructor b && a != b
  | .UnknownPattern a, .CtorPattern d _ | .CtorPattern d _, .UnknownPattern a =>
    env.isConstructor a && a != d
  | _, _ => false

/-- A pattern's head: a constructor and its arguments, or none for a variable (literals are heads of
    an infinite type, never covered). -/
def patHead (env : Environment) : Pattern → Option (Name × List Pattern)
  | .CtorPattern c args => some (c, args)
  | .UnknownPattern u => if env.isConstructor u then some (u, []) else none
  | .LitPattern _ => some (`lit, [])

/-- Whether a value matching `q` (all variables, `n` of them) can escape every row of `rows`: whether
    a wildcard arm after them is reachable (Maranget's usefulness, for a vector of wildcards). -/
partial def useful (env : Environment) (rows : List (List Pattern)) (n : Nat) : Bool :=
  if n == 0 then rows.isEmpty else
  let heads := rows.filterMap fun r => r.head? >>= patHead env
  let sigma := heads.map (·.1) |>.eraseDups
  let complete := match sigma.head? with
    | some c => match env.find? c with
      | some (.ctorInfo ci) => match env.find? ci.induct with
        | some (.inductInfo ii) => ii.ctors.all sigma.contains
        | _ => false
      | _ => false
    | none => false
  if complete then
    sigma.any fun c =>
      let k := (heads.find? (·.1 == c)).map (·.2.length) |>.getD 0
      let spec := rows.filterMap fun r => match r with
        | p :: rest => match patHead env p with
          | some (c', args) => if c' == c then some (args ++ rest) else none
          | none => some ((List.replicate k (.UnknownPattern `_)) ++ rest)
        | [] => none
      useful env spec (k + n - 1)
  else
    let dflt := rows.filterMap fun r => match r with
      | p :: rest => if (patHead env p).isNone then some rest else none
      | [] => none
    useful env dflt (n - 1)

/-- Whether patterns cover their type (a wildcard after them is unreachable). -/
def exhaustive (env : Environment) (ps : List Pattern) : Bool :=
  !useful env (ps.map ([·])) 1

/-- A worker's body as a decision tree: a rule's remaining steps, or one match on an input that the
    rules it gathers all start with, its arms the rules with that pattern (up to renaming). -/
inductive Tree where
  | leaf (rule : Nat) (steps : List ScheduleStep) (outs : List ConstructorExpr)
  | node (explicit : Explicit) (s : Name) (arms : List (Pattern × List Tree)) (wildcard : Bool)
  /-- `specimen.totalShare`: a search that the rules it gathers all start with (up to the names of
      its outputs), run once, the rules' remaining steps under it. -/
  | bind (step : ScheduleStep) (ts : List Tree)
  deriving Inhabited

partial def Tree.rules : Tree → List Nat
  | .leaf i _ _ => [i]
  | .node _ _ arms _ => arms.flatMap fun (_, ts) => ts.flatMap Tree.rules
  | .bind _ ts => ts.flatMap Tree.rules

/-- `specimen.totalShare`: a rule's steps with the checks it starts with moved after the search that
    follows them: they read only what is bound before it, so the rule is the same conjunction, and
    rules that differ only in such leading checks share the search. -/
def leadView (st : List ScheduleStep) : List ScheduleStep :=
  let (cs, rest) := st.span (· matches .Check ..)
  match rest with
  | s@(.SuchThat ..) :: tl => if cs.isEmpty then st else s :: (cs ++ tl)
  | _ => st

/-- Join the rules' leading matches: the rules that match one input first, with pairwise disjoint
    patterns (up to renaming), share one match on it. -/
partial def build (env : Environment) (share : Bool := false) (dv : List Name := []) :
    List (Nat × List ScheduleStep × List ConstructorExpr) → List Tree
  | [] => []
  | items@((i, st, os) :: rest) =>
    let lv (st' : List ScheduleStep) : List ScheduleStep := if share then leadView st' else st'
    match lv st with
    | .Match e s _ :: _ =>
      let (grp, others) := items.partition fun (_, st', _) => match st' with
        | .Match _ s' _ :: _ => s' == s
        | _ => false
      if grp.length < 2 then .leaf i st os :: build env share dv rest else
      let classes := grp.foldl (init := ([] : List (Pattern × List (Nat × List ScheduleStep × List ConstructorExpr))))
        fun cls (j, st', os') => match st' with
          | .Match _ _ p' :: tl =>
            match cls.findIdx? (fun (q, _) => (alpha env q p').isSome) with
            | some k =>
              let (q, mems) := cls[k]!
              let σl := (alpha env q p').get!
              let σ (n : Name) : Name := (σl.lookup n).getD n
              cls.set k (q, mems ++ [(j, tl.map (renStep σ), os'.map (renCE σ))])
            | none => cls ++ [(p', [(j, tl, os')])]
          | _ => cls
      let pats := classes.map (·.1)
      let disj := pats.zipIdx.all fun (p, a) => pats.zipIdx.all fun (q, b) => a == b || disjoint env p q
      if !disj then .leaf i st os :: build env share dv rest else
      let wildcard := !(pats.length == 1 && irrefutableErased env pats[0]!) && !exhaustive env pats
      .node e s (classes.map fun (q, mems) => (q, build env share dv mems)) wildcard :: build env share dv others
    | .SuchThat vs src ps :: tl =>
      -- `specimen.totalShare`: the rules that start with the same search, its outputs renamed to
      -- the first rule's, run it once
      let shareable := share && !(vs.any (dv.contains ·.1)) && !items.isEmpty
      let renameTo (st' : List ScheduleStep) : Option (Name → Name) := match lv st' with
        | .SuchThat vs' src' ps' :: _ =>
          if vs'.length != vs.length || ps' != ps || vs'.any (dv.contains ·.1) then none else
          let pairs := vs'.zip vs
          if !(pairs.all fun ((_, t'), (_, t)) => t' == t) then none else
          let σ (n : Name) : Name := ((pairs.map fun ((a, _), (b, _)) => (a, b)).lookup n).getD n
          if renSrc σ src' == src then some σ else none
        | _ => none
      let (grp, others) := if shareable then items.partition fun (_, st', _) => (renameTo st').isSome
        else ([(i, st, os)], rest)
      if grp.length < 2 then .leaf i st os :: build env share dv rest else
      let mems := grp.map fun (j, st', os') =>
        let σ := (renameTo st').get!
        (j, ((lv st').drop 1).map (renStep σ), os'.map (renCE σ))
      let _ := tl
      .bind (.SuchThat vs src ps) (build env share dv mems) :: build env share dv others
    | _ => .leaf i st os :: build env share dv rest

/-- A search's variables in the order of the relation's arguments: the order of its mode's outputs,
    and of the tuple a `TotalFor` of several of them produces. -/
def searchOrder (vs : List (Name × Option ConstructorExpr)) (args : List ConstructorExpr) :
    List (Name × Option ConstructorExpr) :=
  let pos (v : Name) : Nat := (args.findIdx? fun | .Unknown u => u == v | _ => false).getD 0
  vs.mergeSort fun a b => pos a.1 ≤ pos b.1

/-- The `k`th of `n` components of the right-nested tuple `p`. -/
def projTerm (p : Term) (k n : Nat) : TermElabM Term := do
  let mut t := p
  for _ in [:k] do t ← `(Prod.snd $t)
  if n > 1 && k < n - 1 then t ← `(Prod.fst $t)
  return t

/-- The tuple `(t₁, …, tₙ)`. -/
def tupleTerm (ts : Array Term) : TermElabM Term := do
  let some last := ts.back? | `(())
  let mut t := last
  for x in ts.pop.reverse do t ← `(($x, $t))
  return t

/-- The type `T₁ × … × Tₙ`. -/
def tupleTy (ts : Array Term) : TermElabM Term := do
  let some last := ts.back? | `(Unit)
  let mut t := last
  for x in ts.pop.reverse do t ← `($x × $t)
  return t

partial def substCE (τ : Name → Option ConstructorExpr) : ConstructorExpr → ConstructorExpr
  | .Unknown u => (τ u).getD (.Unknown u)
  | .Ctor c args => .Ctor c (args.map (substCE τ))
  | .TyCtor c args => .TyCtor c (args.map (substCE τ))
  | .FuncApp f args => .FuncApp f (args.map (substCE τ))
  | e => e

/-- The `k`th of `n` components of the right-nested tuple variable `p`, as an expression. -/
def projCE (p : Name) (k n : Nat) : ConstructorExpr := Id.run do
  let mut e : ConstructorExpr := .Unknown p
  for _ in [:k] do e := .FuncApp ``Prod.snd [.Hole, .Hole, e]
  if n > 1 && k < n - 1 then e := .FuncApp ``Prod.fst [.Hole, .Hole, e]
  return e

/-- `fun p => hyp`, the search's variables (in order) its components. -/
def tupleProp (vs : List (Name × Option ConstructorExpr)) (hyp : HypothesisExpr) : TermElabM Term := do
  let n := vs.length
  let τ (u : Name) : Option ConstructorExpr := (vs.findIdx? (·.1 == u)).map fun k => projCE `p k n
  let h ← hypTerm (hyp.1, hyp.2.map (substCE τ))
  `(fun $(mkIdent `p):ident => $h)

/-- `fun p => match p with | (v₁, …, vₙ) => body` over the search's variables, in order. -/
def tupleLam (vs : List (Name × Option ConstructorExpr)) (body : Term) : TermElabM Term := do
  let pat ← tupleTerm (vs.toArray.map fun (v, _) => mkIdent v)
  `(fun $(mkIdent `p):ident => match $(mkIdent `p):ident with | $pat => $body)

/-- The enumerators of the block being derived whose outputs a declared dependency determines
    from their inputs (`specimen.totalOnce`). -/
initialize totalOnceWorkers : IO.Ref (List Name) ← IO.mkRef []

/-- Whether a declared dependency of `rel` determines the positions `outs` from the others. -/
def onceDetermined (rel : Name) (outs : List Nat) : MetaM Bool := do
  if outs.isEmpty then return false
  return (← Specimen.Fundep.depsOf rel).any fun d =>
    d.determinants.all (!outs.contains ·) && outs.all d.dependents.contains

/-- Whether an enumerator's step searches with its outputs determined by its inputs, so it is
    marked `Specimen.Total.once`. -/
def isOnceStep (dv : List Name) : ScheduleStep → TermElabM Bool
  | .SuchThat vs src _ => do
    unless specimen.totalOnce.get (← getOptions) do return false
    if vs.any (dv.contains ·.1) then return false
    match src with
    | .Rec f _ | .MutRec f _ => return (← totalOnceWorkers.get).contains f
    | .NonRec (rel, args) =>
      let outs := args.zipIdx.filterMap fun (a, i) => match a with
        | .Unknown u => if vs.any (·.1 == u) then some i else none
        | _ => none
      onceDetermined rel outs
  | _ => return false

/-- One step of a rule around the code `body` that runs after it. -/
def wrapStep (env : Environment) (enum : Bool) (dv : List Name) (step : ScheduleStep) (body : Term) :
    TermElabM Term := do
  let fail : Term ← if enum then `(Specimen.Fail.fail) else `(false)
  -- a search's continuation: `fun v => k`, or over a tuple of several
  let kontOf (vs : List (Name × Option ConstructorExpr)) (body : Term) : TermElabM Term :=
    if vs.length ≥ 2 then tupleLam vs body else lams vs body
  -- a search of `P`'s `TotalFor` with continuation `k`: bound in a program, `any` in a checker
  let once ← if enum then isOnceStep dv step else pure false
  let dedupOn := specimen.totalDedup.get (← getOptions)
  let searchP (p k : Term) : TermElabM Term :=
    if enum then
      if once then (if dedupOn then `(Specimen.Total.onceD (Specimen.TotalFor.run (P := $p)) >>= $k) else `(Specimen.Total.once (Specimen.TotalFor.run (P := $p)) >>= $k))
      else `(Specimen.TotalFor.run (P := $p) >>= $k)
    else `(Specimen.TotalFor.any (P := $p) $k)
  match step with
    | .Match explicit s p => do
      let lhs ← compilePattern explicit p
      if irrefutableErased env p then `(match $(mkIdent s):ident with | $lhs => $body)
      else `(match $(mkIdent s):ident with | $lhs => $body | _ => $fail)
    | .Check (.NonRec hyp) pol => do
      let h ← hypTerm hyp
      if pol then `(if _ : $h then $body else $fail) else `(if _ : $h then $fail else $body)
    | .Check (.Rec f args) _ | .Check (.MutRec f args) _ => do
      let as ← args.toArray.mapM ctorTerm
      if enum then `(Specimen.Total.guard ($(mkIdent (totalName f false)) $as*) $body)
      else `($(mkIdent (totalName f false)) $as* && $body)
    | .SuchThat vs (.Rec f args) _ | .SuchThat vs (.MutRec f args) _ => do
      let as ← args.toArray.mapM ctorTerm
      let k ← kontOf vs body
      if enum then
        if once then (if dedupOn then `(Specimen.Total.onceD ($(mkIdent (totalName f true)) $as*) >>= $k) else `(Specimen.Total.once ($(mkIdent (totalName f true)) $as*) >>= $k))
        else `($(mkIdent (totalName f true)) $as* >>= $k)
      else `(Specimen.lazyAny ($(mkIdent (totalName f true)) ($monadId:ident := Specimen.LazyM) $as*) $k)
    | .Unconstrained v (.NonRec hyp) _ => do
      -- a value of a finite type: all of them searched (`AllValues`)
      let ty ← hypTerm hyp
      searchP (← `(fun (_ : $ty) => True)) (← `(fun ($(mkIdent v) : $ty) => $body))
    | .SuchThat [v] (.NonRec hyp) _ => do
      let p ← lams [v] (← hypTerm hyp)
      if dv.contains v.1 then
        -- the continuation gets the premise, for a recursive call's termination proof
        let k ← match v.2 with
          | some ty => do `(fun ($(mkIdent v.1) : $(← ctorTerm ty)) _ => $body)
          | none => `(fun $(mkIdent v.1):ident _ => $body)
        if enum then `(Specimen.TotalFor.runD (P := $p) $k) else `(Specimen.TotalFor.anyD (P := $p) $k)
      else searchP p (← lams [v] body)
    | .SuchThat vs (.NonRec hyp) _ => do
      let vs := searchOrder vs hyp.2
      searchP (← tupleProp vs hyp) (← tupleLam vs body)
    | _ => throwError "DeriveTotal: unsupported step"

/-- A rule's remaining steps as a term: a checker's `Bool`, or (`enum`) an enumerator's program. -/
def ruleBody (env : Environment) (enum : Bool) (dv : List Name) (steps : List ScheduleStep)
    (outs : List ConstructorExpr) : TermElabM Term := do
  let mut body ← if enum then do
      let os ← outs.toArray.mapM fun e => do
        let (stx, _) ← (mexpToTSyntax (constructorExprToMExp .allowImplicit e) .Checker).run #[]
        pure stx
      `(pure $(← tupleTerm os))
    else `(true)
  for step in steps.reverse do
    body ← wrapStep env enum dv step body
  return body

/-- A tree's weight: its rules', summed (`Member.weights`). -/
partial def treeWeight (ws : Array Nat) : Tree → Nat
  | .leaf i _ _ => ws.getD i 1
  | .node _ _ arms _ => arms.foldl (fun acc (_, ts) => acc + ts.foldl (fun a t => a + treeWeight ws t) 0) 0
  | .bind _ ts => ts.foldl (fun a t => a + treeWeight ws t) 0

mutual
partial def treesBody (env : Environment) (enum : Bool) (dv : List Name) (ts : List Tree)
    (ws : Array Nat := #[]) : TermElabM Term := do
  -- Balanced, so a rule's disjunct is `log n` deep in the laws' scripts. An enumerator weighs each
  -- side by its rules' weights.
  match ts with
  | [] => if enum then `(Specimen.Fail.fail) else `(false)
  | [t] => do `(($(← treeBody env enum dv ws t)))
  | _ =>
    let mid := ts.length / 2
    let l ← treesBody env enum dv (ts.take mid) ws
    let r ← treesBody env enum dv (ts.drop mid) ws
    if enum then
      let wl := Syntax.mkNumLit (toString ((ts.take mid).foldl (fun a t => a + treeWeight ws t) 0))
      let wr := Syntax.mkNumLit (toString ((ts.drop mid).foldl (fun a t => a + treeWeight ws t) 0))
      `(Specimen.Total.orElseW $wl $wr ($l) ($r))
    else `(($l) || ($r))

partial def treeBody (env : Environment) (enum : Bool) (dv : List Name) (ws : Array Nat := #[]) :
    Tree → TermElabM Term
  | .leaf _ st os => ruleBody env enum dv st os
  | .bind st ts => do wrapStep env enum dv st (← treesBody env enum dv ts ws)
  | .node e s arms wildcard => do
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for (p, ts) in arms do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(← compilePattern e p) => $(← treesBody env enum dv ts ws)))
    if wildcard then
      let fail : Term ← if enum then `(Specimen.Fail.fail) else `(false)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $fail))
    `(match $(mkIdent s):ident with $alts:matchAlt*)
end

/-- (→) by strong induction on the measure (`Nat.strongRecOn`): a recursive call's law is the
    induction hypothesis `ih` at the callee's measure, the callee's conjunct `index` of `size`, its
    decrease proved by `dec`. -/
structure StrongMode where
  ih : Ident
  index : Name → Option Nat
  size : Nat
  dec : TSyntax `tactic

/-- The `k`th of `n` conjuncts of `e` (`(A ∧ (B ∧ C))`). -/
partial def andProj (e : Term) (k n : Nat) : TermElabM Term := do
  if n ≤ 1 then return e
  if k == 0 then `(($e).1) else andProj (← `(($e).2)) (k - 1) (n - 1)

/-- A call's (→), as a function of its hypothesis: a block member's `mp`, or a search's law. `enum` is
    the callee's sort and `caller` the caller's; a checker searches with an enumerator's program at
    `LazyM`. -/
def lawApp (arity : Name → Nat) (enum : Bool) (caller : Bool) (sm : Option StrongMode := none) :
    Source → TermElabM Term
  | .Rec f _ | .MutRec f _ => do
    let holes ← (List.range (arity f)).toArray.mapM fun _ => `(_)
    let mut law ← `(($(mkIdent (mpName f enum)) $holes*))
    if let some sm := sm then
      if let some k := sm.index f then
        let e ← `(($(sm.ih) _ (by $(sm.dec):tactic)))
        law ← `(($(← andProj e k sm.size) $holes* rfl))
    if enum && !caller then `(fun h => $law ((Specimen.lazyAny_iff _ _).mp h)) else pure law
  | .NonRec _ =>
    if caller then `((Specimen.TotalFor.run_holds _).mp) else `((Specimen.TotalFor.any_iff _).mp)

/-- The values a rule's steps search for or draw. -/
def searchedVars (steps : List ScheduleStep) : List Name :=
  steps.flatMap fun
    | .SuchThat vs _ _ => vs.map (·.1)
    | .Unconstrained v _ _ => [v]
    | _ => []

/-- Name a search's values and its premise `hr`, then reduce `h`. -/
def obtainSearched (vs : List Name) : TermElabM (Array (TSyntax `tactic)) := do
  let mut ts := #[]
  for v in vs do
    ts := ts.push (← `(tactic| obtain ⟨$(mkIdent v):ident, h⟩ := h))
  ts := ts.push (← `(tactic| obtain ⟨hr, h⟩ := h))
  ts := ts.push (← `(tactic| try specimen_whnf at h))
  return ts

/-- (→) for one step of a rule, `h` the hypothesis being taken apart. -/
def fwdStep (arity : Name → Nat) (enum : Bool) (dv : List Name) (sm : Option StrongMode) :
    ScheduleStep → TermElabM (Array (TSyntax `tactic))
  | .Match .. => return #[← `(tactic| (try split at h) <;> try specimen_absurd)]
  | .Check (.NonRec _) _ =>
    -- `split` would simplify all of `h`
    return #[← `(tactic| (first | specimen_dite at h | (try split at h)) <;> try specimen_absurd)]
  | .Check src _ => do
    -- `replace` first: an `h` left behind would be the latest `h` again once `subst_vars` reverts
    -- and reintroduces the hypotheses after it
    let split ← if enum then `(tactic| replace h := Specimen.Total.holds_guard.mp h)
      else `(tactic| replace h := (Bool.and_eq_true _ _).mp h)
    return #[split, ← `(tactic| obtain ⟨hr, h⟩ := h),
      ← `(tactic| replace hr := $(← lawApp arity false enum sm src) hr)]
  | step@(.SuchThat vs src@(.NonRec hyp) _) => do
    let decided := vs.any (dv.contains ·.1)
    let mut ts := #[]
    -- `runD`'s law takes the `bind` apart itself
    if enum && !decided then
      ts := ts.push (← `(tactic| replace h := Specimen.LawfulHolds.holds_bind.mp h))
      if ← isOnceStep dv step then ts := ts.push (← `(tactic| first | replace h := Specimen.Total.holds_onceD.mp h | replace h := Specimen.Total.holds_once.mp h))
    if vs.length ≥ 2 then
      let ps ← (searchOrder vs hyp.2).toArray.mapM fun (v, _) =>
        `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent v):ident)
      ts := ts.push (← `(tactic| replace h := $(← lawApp arity true enum sm src) h))
      ts := ts.push (← `(tactic| obtain ⟨p, hr, h⟩ := h))
      ts := ts.push (← `(tactic| obtain ⟨$[$ps],*⟩ := p))
      ts := ts.push (← `(tactic| ((try dsimp only at hr); try specimen_whnf at h)))
      return ts
    let law ← if decided then
        (if enum then `(Specimen.TotalFor.holds_runD.mp) else `((Specimen.TotalFor.anyD_iff _).mp))
      else lawApp arity true enum sm src
    ts := ts.push (← `(tactic| replace h := $law h))
    return ts ++ (← obtainSearched (vs.map (·.1)))
  | step@(.SuchThat vs src _) => do
    let mut ts := #[]
    if enum then ts := ts.push (← `(tactic| replace h := Specimen.LawfulHolds.holds_bind.mp h))
    if enum && (← isOnceStep dv step) then ts := ts.push (← `(tactic| first | replace h := Specimen.Total.holds_onceD.mp h | replace h := Specimen.Total.holds_once.mp h))
    ts := ts.push (← `(tactic| replace h := $(← lawApp arity true enum sm src) h))
    return ts ++ (← obtainSearched (vs.map (·.1)))
  | .Unconstrained v _ _ => do
    let law ← if enum then
        `(tactic| replace h := (Specimen.TotalFor.run_holds _).mp (Specimen.LawfulHolds.holds_bind.mp h))
      else `(tactic| replace h := (Specimen.TotalFor.any_iff _).mp h)
    return #[law, ← `(tactic| obtain ⟨$(mkIdent v):ident, -, h⟩ := h), ← `(tactic| try specimen_whnf at h)]

/-- The end of a rule's (→): apply its constructor. The searched values are passed by the
    constructor's field names, since `assumption` may fill a premise with a hypothesis of the same
    shape about another value. -/
def fwdApply (ctor : Name) (steps : List ScheduleStep) (ri : Nat) : TermElabM (TSyntax `tactic) := do
  let searched := searchedVars steps
  let ci ← getConstInfoCtor ctor
  let named ← forallTelescopeReducing ci.type fun xs _ => xs.toList.filterMapM fun x => do
    let n ← x.fvarId!.getUserName
    let v := Name.mkSimple s!"{n}_r{ri}"
    if searched.contains v then
      return some (← `(Lean.Parser.Term.namedArgument| ($(mkIdent n) := $(mkIdent v))))
    return none
  let app : Term := Syntax.mkApp (mkIdent ctor) (named.toArray.map fun a => ⟨a.raw⟩)
  `(tactic| first
    | (apply $app <;> first | assumption | rfl)
    | specimen_apply $(mkIdent ctor):ident
    | solve_by_elim only [$(mkIdent ctor):ident, rfl, *]
    -- last, so that the error shows what is left
    | (apply $(mkIdent ctor) <;> try first | assumption | rfl))

/-- (→) for a rule's remaining steps, `h` its hypothesis: split it, then apply the constructor. -/
def fwdScript (arity : Name → Nat) (enum : Bool) (dv : List Name) (ctor : Name) (steps : List ScheduleStep)
    (outs : List ConstructorExpr) (ri : Nat := 0) (sm : Option StrongMode := none) :
    TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in steps do
    ts := ts ++ (← fwdStep arity enum dv sm step)
  ts := ts.push (← `(tactic| subst_vars))
  if enum then
    let holes ← outs.toArray.mapM fun _ => `(_)
    ts := ts.push (← `(tactic| refine ⟨$[$holes],*, ?_, Specimen.LawfulHolds.holds_pure.mp h⟩))
  ts := ts.push (← fwdApply ctor steps ri)
  let gs ← ts.mapM fun t => `(tactic| all_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- (←) for one step of a rule. `bound` are the constructor's fields named after the values the rule
    searches for; with `ih`, a recursive premise's law is an induction hypothesis (`mprByRec`). -/
def bwdStep (arity : Name → Nat) (enum : Bool) (dv : List Name) (bound : List Name) (ih : Bool) :
    ScheduleStep → TermElabM (Array (TSyntax `tactic))
  | .Match .. => return #[]
  | .Check (.NonRec _) _ =>
    return #[← `(tactic| first | specimen_dite | (try (split <;> try contradiction)))]
  | .Check (.Rec f _) _ | .Check (.MutRec f _) _ => do
    let holes ← (List.range (arity f)).toArray.mapM fun _ => `(_)
    let pr ← if ih then `(by assumption)
      else `($(mkIdent (mprName f false)) $holes* (by assumption))
    if enum then return #[← `(tactic| refine Specimen.Total.holds_guard.mpr ⟨$pr, ?_⟩)]
    return #[← `(tactic| refine (Bool.and_eq_true _ _).mpr ⟨$pr, ?_⟩)]
  | step@(.SuchThat vs (.Rec f _) _) | step@(.SuchThat vs (.MutRec f _) _) => do
    let bind ← if enum then
        if ← isOnceStep dv step then
          `(tactic| (apply Specimen.LawfulHolds.holds_bind.mpr; first | apply Specimen.Total.holds_onceD.mpr | apply Specimen.Total.holds_once.mpr))
        else `(tactic| apply Specimen.LawfulHolds.holds_bind.mpr)
      else `(tactic| apply (Specimen.lazyAny_iff _ _).mpr)
    if ih then return #[bind, ← `(tactic| apply_assumption)]
    let ins ← (List.range (arity f)).toArray.mapM fun _ => `(_)
    let holes := ins ++ (← vs.toArray.mapM fun (v, _) => if bound.contains v then `($(mkIdent v):ident) else `(_))
    return #[bind, ← `(tactic| refine $(mkIdent (mprName f true)) $holes* (by assumption) ?_),
      ← `(tactic| try specimen_whnf)]
  | step@(.SuchThat vs (.NonRec _) _) => do
    -- the witnesses are the named fields: with `_`, `assumption` may pick a premise about another value
    let holes ← vs.toArray.mapM fun (v, _) => if bound.contains v then `($(mkIdent v):ident) else `(_)
    let mut ts := #[]
    if vs.any (dv.contains ·.1) then
      if enum then ts := ts.push (← `(tactic| apply Specimen.TotalFor.holds_runD.mpr))
      else ts := ts.push (← `(tactic| apply (Specimen.TotalFor.anyD_iff _).mpr))
    else if enum then
      ts := ts.push (← `(tactic| apply Specimen.LawfulHolds.holds_bind.mpr))
      if ← isOnceStep dv step then ts := ts.push (← `(tactic| first | apply Specimen.Total.holds_onceD.mpr | apply Specimen.Total.holds_once.mpr))
      ts := ts.push (← `(tactic| apply (Specimen.TotalFor.run_holds _).mpr))
    else
      ts := ts.push (← `(tactic| apply (Specimen.TotalFor.any_iff _).mpr))
    if vs.length ≥ 2 then
      ts := ts.push (← `(tactic| refine ⟨$(← tupleTerm holes), by first | assumption | rfl, ?_⟩))
    else
      ts := ts.push (← `(tactic| refine ⟨$[$holes],*, by first | assumption | rfl, ?_⟩))
    return ts.push (← `(tactic| try specimen_whnf))
  | .Unconstrained v _ _ => do
    let pick ← if enum then
        `(tactic| refine Specimen.LawfulHolds.holds_bind.mpr
          ((Specimen.TotalFor.run_holds _).mpr ⟨$(mkIdent v), trivial, ?_⟩))
      else `(tactic| refine Specimen.TotalFor.any_of $(mkIdent v) trivial ?_)
    return #[pick, ← `(tactic| try specimen_whnf)]

/-- (←) for a rule's remaining steps: discharge them by the constructor's premises, and an
    enumerator's final `pure` by `hk`. -/
def bwdScript (arity : Name → Nat) (enum : Bool) (dv : List Name) (steps : List ScheduleStep)
    (bound : List Name := []) (ih : Bool := false) : TermElabM (TSyntax `tactic) := do
  let mut ts : Array (TSyntax `tactic) := #[]
  for step in steps do
    ts := ts.push (← `(tactic| try specimen_whnf))
    ts := ts ++ (← bwdStep arity enum dv bound ih step)
  ts := ts.push (← `(tactic| try specimen_whnf))
  if enum then
    ts := ts.push (← `(tactic| exact Specimen.LawfulHolds.holds_pure.mpr hk))
  else
    ts := ts.push (← `(tactic| rfl))
  -- `any_goals`: a goal for a drawn value's witness takes none of the steps
  let gs ← ts.mapM fun t => `(tactic| first | done | any_goals $t:tactic)
  `(tactic| ($[$gs]*))

/-- The path to the `i`th of `n` disjuncts of `treesBody`'s balanced disjunction, as a term with a
    hole. -/
partial def disjPath (enum : Bool) (i n : Nat) : TermElabM Term := do
  if n ≤ 1 then `(?_)
  else
    let mid := n / 2
    let or : Term ← if enum then `(Specimen.Total.holds_orElseW.mpr) else `(Bool.or_eq_true_iff.mpr)
    if i < mid then `($or (Or.inl $(← disjPath enum i mid)))
    else `($or (Or.inr $(← disjPath enum (i - mid) (n - mid))))

mutual
/-- (→) for `h : (t₁ || … || tₙ) = true`. -/
partial def fwdTrees (arity : Name → Nat) (enum : Bool) (dv : List Name) (ctors : Array Name) (ts : List Tree)
    (sm : Option StrongMode := none) :
    TermElabM (TSyntax `tactic) := do
  match ts with
  | [] => `(tactic| first | specimen_absurd | contradiction)
  | [t] => fwdTree arity enum dv ctors sm t
  | _ =>
    -- split as `treesBody` splits
    let mid := ts.length / 2
    let l ← fwdTrees arity enum dv ctors (ts.take mid) sm
    let r ← fwdTrees arity enum dv ctors (ts.drop mid) sm
    let or : Term ← if enum then `(Specimen.Total.holds_orElseW.mp) else `(Bool.or_eq_true_iff.mp)
    `(tactic| (replace h := $or h; rcases h with h | h
               next => $l:tactic
               next => $r:tactic))

partial def fwdTree (arity : Name → Nat) (enum : Bool) (dv : List Name) (ctors : Array Name)
    (sm : Option StrongMode := none) : Tree → TermElabM (TSyntax `tactic)
  | .leaf i st os => fwdScript arity enum dv ctors[i]! st os i sm
  | .bind st ts => do
    -- the shared search's (→) split, then its rules' as the disjunction under it
    let pre ← fwdStep arity enum dv sm st
    let gs ← pre.mapM fun t => `(tactic| all_goals $t:tactic)
    `(tactic| ($[$gs]*; all_goals $(← fwdTrees arity enum dv ctors ts sm):tactic))
  | .node _ s [(p, ts)] false => do
    -- a structure's one constructor: Lean may have compiled the match away (to projections), so
    -- `split` would take the next `if` (another rule's check); take the variable apart instead
    if irrefutableErased (← getEnv) p then
      return ← `(tactic| (cases $(mkIdent s):ident; (try dsimp only at h); $(← fwdTrees arity enum dv ctors ts sm):tactic))
    `(tactic| (split at h; next => $(← fwdTrees arity enum dv ctors ts sm):tactic; all_goals first | specimen_absurd | contradiction))
  | .node _ _ arms _ => do
    let mut nexts : Array (TSyntax `tactic) := #[]
    for (_, ts) in arms do
      nexts := nexts.push (← `(tactic| next => $(← fwdTrees arity enum dv ctors ts sm):tactic))
    `(tactic| (split at h; $[$nexts]*; all_goals first | specimen_absurd | contradiction))
end

mutual
/-- (←) for rule `i`: in `(t₁ || … || tₙ) = true`, its tree's disjunct. -/
partial def bwdTrees (arity : Name → Nat) (enum : Bool) (dv : List Name) (ts : List Tree) (i : Nat)
    (bound : List Name := []) (ih : Bool := false) :
    TermElabM (TSyntax `tactic) := do
  let some j := ts.findIdx? (·.rules.contains i) | `(tactic| fail "DeriveTotal: rule not found")
  let t ← bwdTree arity enum dv ts[j]! i bound ih
  if ts.length == 1 then return t
  `(tactic| (refine $(← disjPath enum j ts.length); $t:tactic))

partial def bwdTree (arity : Name → Nat) (enum : Bool) (dv : List Name) (t : Tree) (i : Nat)
    (bound : List Name := []) (ih : Bool := false) : TermElabM (TSyntax `tactic) :=
  match t with
  | .leaf _ st _ => bwdScript arity enum dv st bound ih
  | .bind st ts => do
    -- the shared search's (←) step, then rule `i`'s disjunct under it
    let pre ← bwdStep arity enum dv bound ih st
    let gs ← pre.mapM fun t => `(tactic| first | done | any_goals $t:tactic)
    `(tactic| ((try specimen_whnf); $[$gs]*; (try specimen_whnf); $(← bwdTrees arity enum dv ts i bound ih):tactic))
  | .node _ _ arms _ => do
    let some (_, ts) := arms.find? (fun (_, ts) => ts.any (·.rules.contains i))
      | `(tactic| fail "DeriveTotal: rule not found")
    `(tactic| ((try specimen_whnf); $(← bwdTrees arity enum dv ts i bound ih):tactic))
end

/-- The constructors an expression names. -/
partial def exprCtors : ConstructorExpr → List Name
  | .Ctor c args => c :: args.flatMap exprCtors
  | .TyCtor _ args | .FuncApp _ args => args.flatMap exprCtors
  | _ => []

/-- The constructors a pattern names. -/
partial def patCtors : Pattern → List Name
  | .UnknownPattern u => [u]
  | .CtorPattern c args => c :: args.flatMap patCtors
  | .LitPattern _ => []

/-- Decidable checks moved before the recursive checks and searches that precede them, where what
    they check is bound by then: a failing check then stops the rule before its recursion. Matches
    and checks keep their order. -/
def hoistChecks (env : Environment) (inputs : List Name) (steps : List ScheduleStep) : List ScheduleStep := Id.run do
  let mut out : Array ScheduleStep := #[]
  for step in steps do
    match step with
    | .Check (.NonRec (_, args)) _ =>
      let vs := args.flatMap varsInConstructorExpr
      let mut floor := 0
      for h : k in [:out.size] do
        match out[k] with
        | .Match .. | .Check (.NonRec _) _ => floor := k + 1
        | _ => pure ()
      let mut p := floor
      while p < out.size && !(vs.all fun v => inputs.contains v || (boundVars env (out.extract 0 p).toList).contains v) do
        p := p + 1
      out := ((out.extract 0 p).push step) ++ out.extract p out.size
    | _ => out := out.push step
  return out.toList

/-- The variables a step reads: its source's arguments, or the value it matches on. -/
def stepReads : ScheduleStep → List Name
  | .Match _ s _ => [s]
  | .Check src _ | .SuchThat _ src _ | .Unconstrained _ src _ => match src with
    | .NonRec (_, args) | .Rec _ args | .MutRec _ args => args.flatMap varsInConstructorExpr

/-- A checker's search whose premise mentions only the values it searches for (a finite type's
    values, say), moved to just before the first step that reads them. Searches are existentials,
    so the order does not change what is decided; it changes the work. Before, the steps between
    ran once for each of its values, though they do not depend on them, and a wrong value was only
    found out after them. -/
def sinkConstSearches (steps : List ScheduleStep) : List ScheduleStep := Id.run do
  let mut out := steps.toArray
  let mut i := 0
  let mut fuel := out.size * out.size + 1
  while i < out.size && fuel > 0 do
    fuel := fuel - 1
    let some st := out[i]? | break
    match st with
    | ScheduleStep.SuchThat vs (.NonRec (_, args)) _ =>
      let outs := vs.map (·.1)
      if (args.flatMap varsInConstructorExpr).all outs.contains then
        let mut j := i + 1
        while j < out.size && !(((out[j]?.map stepReads).getD []).any outs.contains) do j := j + 1
        if j > i + 1 then
          out := ((out.extract 0 i ++ out.extract (i + 1) j).push st) ++ out.extract j out.size
          continue
    | _ => pure ()
    i := i + 1
  return out.toList

/-- A checker's search `[v] ← P v` over a finite value, right before a step on `Q` whose argument
    `k` mentions `v` and is determined (a declared dependency of `Q`) by arguments already known.
    The search guesses `v` and then checks `Q` at it; this reads the argument off `Q` instead:
    `[t] ← Q … t …`, `match t with ⟨qargs[k]⟩`, `check P v`. Both decide the same conjunction.
    Runs after `sinkConstSearches`, which puts the search right before its first reader. -/
def inferThenMatch (steps : List ScheduleStep) : MetaM (List ScheduleStep) := do
  let mut out : Array ScheduleStep := #[]
  let mut rest := steps
  while true do
    match rest with
    | [] => break
    | st@(ScheduleStep.SuchThat [(v, _)] (.NonRec (p, pargs)) _) :: nx :: tl =>
      let inputFree := (pargs.flatMap varsInConstructorExpr).all (· == v)
      let qv : Option (List (Name × Option ConstructorExpr) × Name × List ConstructorExpr × ProducerSort) :=
        match nx with
        | .SuchThat outs (.NonRec (q, qargs)) ps => some (outs, q, qargs, ps)
        | .Check (.NonRec (q, qargs)) true => some ([], q, qargs, .Enumerator)
        | _ => none
      let some (outs, q, qargs, ps) := qv | out := out.push st; rest := nx :: tl; continue
      unless inputFree do out := out.push st; rest := nx :: tl; continue
      let outNames := v :: outs.map (·.1)
      let mentions := qargs.zipIdx.filter fun (a, _) => (varsInConstructorExpr a).contains v
      let mut done := false
      if let [(a, k)] := mentions then
        if let some pat := patternOfConstructorExpr a then
          for d in ← Specimen.Fundep.depsOf q do
            let detKnown := d.determinants.all fun i => match qargs[i]? with
              | some e => !(varsInConstructorExpr e).any outNames.contains
              | none => false
            if detKnown && d.dependents.contains k && !d.determinants.contains k then
              let t := v.appendAfter "_inf"
              let qargs' := qargs.set k (.Unknown t)
              -- in argument order, the order the search's tuple and its proofs use
              let q' : ScheduleStep := .SuchThat (searchOrder (outs ++ [(t, none)]) qargs') (.NonRec (q, qargs')) ps
              out := out ++ #[q', .Match .allowImplicit t pat, .Check (.NonRec (p, pargs)) true]
              done := true
              break
      if done then rest := tl
      else out := out.push st; rest := nx :: tl
    | st :: tl => out := out.push st; rest := tl
  return out.toList

/-- The measure a certificate gives member `f`, if it is well-founded. -/
def certMeasure (ms : Array Member) (cert : SizeChange.Cert) (f : Nat) : TermElabM (Option Term) := do
  let sz (p : Nat) : TermElabM Term := `(sizeOf $(mkIdent ms[f]!.inputs[p]!))
  match cert with
  | .none => return none
  | .structural c | .single c => return some (← sz c[f]!)
  | .sum S =>
    let ts ← S[f]!.toArray.mapM sz
    let mut t := ts[0]!
    for x in ts.extract 1 ts.size do t ← `($t + $x)
    return some t
  | .scaled c r k =>
    `($(Syntax.mkNumLit (toString k)) * $(← sz c[f]!) + $(Syntax.mkNumLit (toString r[f]!)))
  | .lex L =>
    let ts ← L[f]!.toArray.mapM fun | some p => sz p | none => `((0 : Nat))
    if ts.size == 1 then return some ts[0]! else
    let mut t := ts.back!
    for x in ts.pop.reverse do t ← `(($x, $t))
    return some t

def certString (ms : Array Member) : SizeChange.Cert → String
  | .none => "not recursive"
  | .structural c => s!"structural on {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!}"
  | .single c => s!"well-founded, sizeOf {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!}"
  | .sum S => s!"well-founded, sum of sizeOf {(List.range ms.size).map fun f => S[f]!.map (ms[f]!.inputs[·]!)}"
  | .scaled c r k => s!"well-founded, {k} * sizeOf {(List.range ms.size).map fun f => ms[f]!.inputs[c[f]!]!} + {r.toList}"
  | .lex L => s!"well-founded, lexicographic {(List.range ms.size).map fun f => L[f]!.map fun | some p => toString ms[f]!.inputs[p]! | none => "0"}"

/-- The names a binder list binds, as `intro` patterns (an instance's: `_`), and those of its explicit
    binders, as arguments. -/
def binderNames (bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) : TermElabM (Array Term × Array Term) := do
  let mut pats : Array Term := #[]
  let mut args : Array Term := #[]
  for b in bs do
    let b := b.raw
    if b.getKind == ``Lean.Parser.Term.instBinder then pats := pats.push (← `(_))
    else
      for id in b[1].getArgs do
        pats := pats.push ⟨id⟩
        if b.getKind == ``Lean.Parser.Term.explicitBinder then args := args.push ⟨id⟩
  return (pats, args)

/-- One constructor's case of a member's (←) through the recursor: the constructor's fields, named
    as the scripts name them (`none`: unnamed), and the script. -/
structure RecCase where
  names : List (Option Name)
  script : TSyntax `tactic
  deriving Inhabited

/-- What `mprByRec` needs of a member. -/
structure RecMpr where
  rel : Name
  enum : Bool
  args : List Name
  inputs : List Name
  outputs : List Name
  /-- The total worker and the (←) theorem. -/
  total : Name
  mpr : Name
  kont : Ident
  hk : Ident
  cases : Array RecCase
  deriving Inhabited

/-- A block's commands: definitions and (→) laws, (←) laws by structural recursion, `iff`s and
    instances, and the input to `mprByRec`. -/
structure BlockCmds where
  pre : Array (TSyntax `command)
  mprs : Array (TSyntax `command)
  post : Array (TSyntax `command)
  recs : Array RecMpr

/-- An enumerator's law's predicate on its outputs. -/
def kontId : Ident := mkIdent `kont

/-- The strong induction's hypothesis and measure variable. -/
def ihId : Ident := mkIdent `ih
def measureId : Ident := mkIdent `μn

/-- What a member's commands share. -/
structure MemberStx where
  /-- The total worker, and its equation lemma. -/
  w : Ident
  eqDef : Ident
  rel : Ident
  ins : Array Term
  args : Array Term
  outs : Array Term
  /-- The outputs' type and value (a tuple of several). -/
  outTy : Term
  outTup : Term
  /-- The definition's binders, and the laws' (an enumerator's with `LawfulHolds` and `kont`). -/
  defBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  lawBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  resTy : Term
  /-- The law's sides: `w ins = true` or `Holds (w ins) kont`, and the relation. -/
  call : Term
  rhs : Term

def memberStx (m : Member) : TermElabM MemberStx := do
  let w := mkIdent (totalName m.worker m.enum)
  let ins : Array Term := m.inputs.toArray.map fun n => mkIdent n
  let args : Array Term := m.args.toArray.map fun n => mkIdent n
  let outs : Array Term := m.outputs.toArray.map fun (n, _) => mkIdent n
  let outTy ← tupleTy (m.outputs.toArray.map (·.2))
  let outTup ← tupleTerm outs
  let kb ← `(Lean.Parser.Term.bracketedBinderF| ($kontId : $outTy → Prop))
  let mbs ← monadBinders false m.outLevel
  let mlbs ← monadBinders true m.outLevel
  let defBinders := if m.enum then mbs ++ m.binders else m.binders
  let lawBinders := if m.enum then (mlbs ++ m.binders).push kb else m.binders
  let resTy ← if m.enum then `($monadId $outTy) else `(Bool)
  let call ← if m.enum then `(Specimen.LawfulHolds.Holds ($w ($monadId:ident := $monadId) $ins*) $kontId)
    else `($w $ins* = true)
  let rel := mkIdent m.key.inductiveName
  let rhs ← if m.enum then do
      let mut rhs : Term ← `(@$rel $args* ∧ $kontId $outTup)
      for (o, ty) in m.outputs.reverse do rhs ← `(Exists fun ($(mkIdent o) : $ty) => $rhs)
      pure rhs
    else `(@$rel $args*)
  return { w, eqDef := mkIdent (totalName m.worker m.enum ++ `eq_def), rel, ins, args, outs,
           outTy, outTup, defBinders, lawBinders, resTy, call, rhs }

/-- The `sizeOf` equations of the constructors the block matches on and passes to recursive calls,
    and `id_eq` (an argument wrapped in `id` has the argument's size). -/
def sizeOfSpecs (env : Environment) (ms : Array Member) : Array Ident := Id.run do
  let mut specs : Array Ident := #[]
  for m in ms do
    for r in m.rules do
      for step in r.steps do
        let cs := match step with
          | .Match _ _ p => patCtors p
          | .Check (.Rec _ args) _ | .Check (.MutRec _ args) _
          | .SuchThat _ (.Rec _ args) _ | .SuchThat _ (.MutRec _ args) _ => args.flatMap exprCtors
          | _ => []
        for c in cs do
          let n := c ++ `sizeOf_spec
          if env.contains n && !specs.any (·.getId == n) then specs := specs.push (mkIdent n)
  return specs.push (mkIdent ``id_eq)

/-- Whether a recursive call after step `j` takes `v`. -/
def usedLater (steps : List ScheduleStep) (j : Nat) (v : Name) : Bool :=
  steps.drop (j + 1) |>.any fun
    | .Check (.Rec _ as) _ | .Check (.MutRec _ as) _
    | .SuchThat _ (.Rec _ as) _ | .SuchThat _ (.MutRec _ as) _ =>
      as.any fun a => (varsInConstructorExpr a).contains v
    | _ => false

/-- The searched values that a later recursive call takes and a size summary bounds, and the
    summaries' lemmas. These searches use `anyD`/`runD`, so the call's termination proof has the
    premise. -/
def boundedSearches (sums : Name → List (SizeSummary.Fact × Name))
    (items : List (Nat × List ScheduleStep × List ConstructorExpr)) : List Name × List Name := Id.run do
  let mut dv : List Name := []
  let mut sizeLemmas : List Name := []
  for (_, steps, _) in items do
    for (st, j) in steps.zipIdx do
      let .SuchThat [(v, _)] (.NonRec (r, args)) _ := st | continue
      unless (sums r).any fun (f, _) => f.ins.length == 1 && args[f.out]? == some (.Unknown v) do continue
      if usedLater steps j v then
        dv := v :: dv
        for (_, lem) in sums r do
          unless sizeLemmas.contains lem do sizeLemmas := sizeLemmas ++ [lem]
  return (dv, sizeLemmas)

/-- The tactics for the block's decreases: `dec` proves one, `sized` adds the size summaries' bounds,
    and the `decreasing_by` clause runs both. `simp_all` comes last since it rewrites every
    hypothesis, the body's among them; `subst_vars` only when `omega` alone fails. -/
def decreasingTactics (specs : Array Ident) (sizeLemmas : List Name) :
    TermElabM (TSyntax `tactic × TSyntax `tactic × TSyntax ``Lean.Parser.Termination.decreasingBy) := do
  let dec ← `(tactic| first
    | omega
    | ((try simp only [$[$specs:ident],*] at this); (try simp only [$[$specs:ident],*]); omega)
    | (simp_all only [$[$specs:ident],*]; omega))
  let mut haves : Array (TSyntax `tactic) := #[]
  for lem in sizeLemmas do
    haves := haves.push (← `(tactic| all_goals (try have := $(mkIdent lem) ‹_›)))
  let sized ← if haves.isEmpty then `(tactic| skip) else `(tactic| ($[$haves]*))
  -- `simp_wf` unwraps a mutual block's obligations (`invImage` over a `PSum`)
  let decBy ← `(Lean.Parser.Termination.decreasingBy| decreasing_by all_goals (try simp_wf); $sized:tactic; all_goals first | omega | (try subst_vars); all_goals first
    | $dec:tactic
    | (apply Prod.Lex.left; $dec:tactic)
    | (apply Prod.Lex.right; first
        | $dec:tactic
        | (apply Prod.Lex.left; $dec:tactic)
        | (apply Prod.Lex.right; $dec:tactic))
    | decreasing_tactic)
  return (dec, sized, decBy)

/-- `t` after unfolding the total worker once (at `h`, or in the goal). Simprocs are off: they would
    simplify away the body's shape, which the scripts follow. -/
def unfoldThen (eqDef : Ident) (t : TSyntax `tactic) (atH : Bool := false) : TermElabM (TSyntax `tactic) :=
  if atH then
    `(tactic| set_option simprocs false in
      (rw [$eqDef:ident] at h
       $t:tactic))
  else
    `(tactic| set_option simprocs false in
      (rw [$eqDef:ident]
       $t:tactic))

/-- The value a rule draws for the conclusion's argument `k?`, when that argument is an output the
    rule names `.Unknown v` and `v` is among its draws. -/
def outputDraw? (outIdxs : List Nat) (outs : List ConstructorExpr) (draws : List Name) :
    Option Nat → Option Name
  | none => none
  | some k => match outIdxs.idxOf? k with
    | none => none
    | some p => match outs[p]? with
      | some (.Unknown v) => draws.find? (·.toString == v.toString)
      | _ => none

/-- A member's (←) by structural recursion on the derivation, each constructor its rule's place in
    the tree, and its cases for `mprByRec`. A constructor's fields that the rule searches for are
    named as the rule names them, so that each is the search's witness. -/
def mprCmd (arity : Name → Nat) (m : Member) (x : MemberStx) (dv : List Name) (trees : List Tree)
    (items : List (Nat × List ScheduleStep × List ConstructorExpr)) (recursive : Bool) :
    TermElabM (TSyntax `command × Array RecCase) := do
  let ctors := m.rules.toArray.map (·.ctor)
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut cases : Array RecCase := #[]
  for h : i in [:ctors.size] do
    let draws := searchedVars ((items[i]?.map (·.2.1)).getD [])
    let outs := (items[i]?.map (·.2.2)).getD []
    let ci ← getConstInfoCtor ctors[i]
    -- each field's name and the conclusion argument it is, if it is one
    let fields ← forallTelescopeReducing ci.type fun xs concl => do
      let cargs := concl.getAppArgs
      xs.toList.zipIdx.mapM fun (x, j) => do
        return (j, ← x.fvarId!.getUserName, (List.range cargs.size).find? fun k => cargs[k]! == x)
    let named := fields.map fun (j, n, _) =>
      if j < ci.numParams then none
      else draws.find? (·.toString == (n.appendAfter s!"_r{i}").toString)
    -- A parameter cannot be named in the pattern. When it is an output a generator's schedule (read as
    -- an enumerator's under `preferTotal`) draws, under the output's name, that draw is the output.
    let aliases := fields.filterMap fun (j, _, k?) =>
      if j < ci.numParams then
        (outputDraw? m.key.outputIndices outs draws k?).bind fun v =>
          (k?.bind (m.args[·]?)).map fun o => (v, o)
      else none
    let pats ← named.mapM fun | some v => `($(mkIdent v):ident) | none => `(_)
    let named := named.zipIdx.map fun (v?, j) => v? <|> (fields[j]?.bind fun (_, _, k?) =>
      aliases.find? (fun (_, o) => (k?.bind (m.args[·]?)) == some o) |>.map (·.1))
    let t ← bwdTrees arity m.enum dv trees i (named.filterMap id)
    let tIH ← bwdTrees arity m.enum dv trees i (named.filterMap id) (ih := true)
    cases := cases.push { names := named, script := ← unfoldThen x.eqDef tIH }
    let mut rhs : Term ← `(by $(← unfoldThen x.eqDef t):tactic)
    for (v, o) in aliases do rhs ← `(let $(mkIdent v) := $(mkIdent o); $rhs)
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent ctors[i]) $(pats.toArray)* => $rhs))
  let mut bs := x.lawBinders
  for (o, ty) in m.outputs do
    bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent o) : $ty)))
  bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| (hr : @$(x.rel) $(x.args)*)))
  if m.enum then
    bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| (hk : $kontId $(x.outTup))))
  let body ← `(match hr with $alts:matchAlt*)
  let mprId := mkIdent (mprName m.worker m.enum)
  let cmd ← if recursive then
      `(command| theorem $mprId:ident $bs* : $(x.call) := $body termination_by structural hr)
    else `(command| theorem $mprId:ident $bs* : $(x.call) := $body)
  return (cmd, cases)

/-- A member's law, `iff` of its (→) and (←). -/
def iffCmd (m : Member) (x : MemberStx) : TermElabM (TSyntax `command) := do
  let lawId := mkIdent (lawName m.worker m.enum)
  let mpId := mkIdent (mpName m.worker m.enum)
  let mprId := mkIdent (mprName m.worker m.enum)
  let (bs, ins, outs) := (x.lawBinders, x.ins, x.outs)
  if m.enum then
    `(command| theorem $lawId:ident $bs* : $(x.call) ↔ $(x.rhs) :=
      ⟨$mpId $ins* $kontId, fun ⟨$outs,*, hr, hk⟩ => $mprId $ins* $kontId $outs* hr hk⟩)
  else `(command| theorem $lawId:ident $bs* : $(x.call) ↔ $(x.rhs) := ⟨$mpId $ins*, $mprId $ins*⟩)

/-- A member's instances: `Decidable` for a checker, `TotalFor` for an enumerator (of its outputs'
    tuple when it has several).

    Under `specimen.preferTotal` a checker also gets the `DecOpt` instance that runs the total worker,
    `DecOpt.ofTotal`: the fuelled worker's own instance (`MakeConstrainedProducerInstance`) is then of
    lower priority, so `DecOpt.decOpt (R ins) n` is `.ok (W.dec ins)` for every `n`. The laws of that
    instance are `W.dec_iff`'s, read through `DecOpt.ofTotal` (`Specimen.Correctness`). -/
def instCmd (m : Member) (x : MemberStx) : TermElabM (Array (TSyntax `command)) := do
  let lawId := mkIdent (lawName m.worker m.enum)
  let (w, rel, ins, args, outs, outTup) := (x.w, x.rel, x.ins, x.args, x.outs, x.outTup)
  let ibs := m.binders
  unless m.enum do
    let dec ← `(command| instance $ibs:bracketedBinder* : Decidable (@$rel $args*) :=
      decidable_of_iff _ ($lawId $ins*))
    unless specimen.preferTotal.get (← getOptions) do return #[dec]
    let decOpt ← `(command| instance $(mkIdent (Idents.totalDecOptInstName m.worker)):ident $ibs:bracketedBinder* :
        DecOpt (@$rel $args*) := DecOpt.ofTotal _ ($lawId $ins*))
    return #[dec, decOpt]
  return #[← match m.outputs with
  | [(o, ty)] =>
    `(command| instance $ibs:bracketedBinder* :
        Specimen.TotalFor $ty (fun $(mkIdent o):ident => @$rel $args*) :=
      ⟨$w $ins*, fun $kontId => $lawId $ins* $kontId⟩)
  | _ =>
    let n := m.outputs.length
    let p := mkIdent `p
    let mut pargs : Array Term := #[]
    for a in m.args do
      match m.outputs.findIdx? (·.1 == a) with
      | some k => pargs := pargs.push (← projTerm p k n)
      | none => pargs := pargs.push (mkIdent a)
    `(command| instance $ibs:bracketedBinder* :
        Specimen.TotalFor $(x.outTy) (fun $p:ident => @$rel $pargs*) :=
      ⟨$w $ins*, fun $kontId => ($lawId $ins* $kontId).trans
         ⟨fun ⟨$outs,*, h₁, h₂⟩ => ⟨$outTup, h₁, h₂⟩, fun ⟨$outTup, h₁, h₂⟩ => ⟨$outs,*, h₁, h₂⟩⟩⟩)]

/-- A member's total worker under `cert`, and, given its proof, its (→) as a recursive theorem with
    the same measure. -/
def workerCmds (ms : Array Member) (f : Nat) (x : MemberStx) (cert : SizeChange.Cert) (body stmt : Term)
    (proof : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq))
    (decBy : TSyntax ``Lean.Parser.Termination.decreasingBy) :
    TermElabM (TSyntax `command × Option (TSyntax `command)) := do
  let m := ms[f]!
  let (w, dbs, bs, resTy) := (x.w, x.defBinders, x.lawBinders, x.resTy)
  let mpId := mkIdent (mpName m.worker m.enum)
  match cert, ← certMeasure ms cert f with
  | .structural c, _ =>
    let arg := mkIdent m.inputs[c[f]!]!
    let defn ← `(command| def $w:ident $dbs* : $resTy := $body termination_by structural $arg:ident)
    let mp ← proof.mapM fun proof => `(command| theorem $mpId:ident $bs* : $stmt := by $proof
        termination_by sizeOf $arg:ident
        $decBy:decreasingBy)
    return (defn, mp)
  | _, some μ =>
    let defn ← `(command| def $w:ident $dbs* : $resTy := $body
        termination_by $μ:term
        $decBy:decreasingBy)
    let mp ← proof.mapM fun proof => `(command| theorem $mpId:ident $bs* : $stmt := by $proof
        termination_by $μ:term
        $decBy:decreasingBy)
    return (defn, mp)
  | _, none =>
    let defn ← `(command| def $w:ident $dbs* : $resTy := $body)
    let mp ← proof.mapM fun proof => `(command| theorem $mpId:ident $bs* : $stmt := by $proof)
    return (defn, mp)

/-- A member's part in the (→) strong induction: its conjunct of the motive,
    `∀ bs, μ = μn → stmt`, the step's proof, and what projecting its law needs. -/
structure StrongPart where
  conjunct : Term
  proof : Term
  mpId : Ident
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  stmt : Term
  args : Array Term

def strongPart (arity : Name → Nat) (ms : Array Member) (f : Nat) (x : MemberStx)
    (cert : SizeChange.Cert) (dv : List Name) (trees : List Tree) (stmt : Term)
    (dec sized : TSyntax `tactic) : TermElabM StrongPart := do
  let m := ms[f]!
  let μ ← match cert, ← certMeasure ms cert f with
    | .structural c, _ => `(sizeOf $(mkIdent m.inputs[c[f]!]!))
    | _, some μ => pure μ
    | _, none => `(0)
  let decS ← `(tactic| first | omega | ($sized:tactic; first | omega | ((try subst_vars); $dec:tactic)))
  let sm : StrongMode := { ih := ihId, index := fun w => ms.findIdx? (·.worker == w), size := ms.size, dec := decS }
  let fwd ← fwdTrees arity m.enum dv (m.rules.toArray.map (·.ctor)) trees sm
  let (pats, as) ← binderNames x.lawBinders
  let bs := x.lawBinders
  return {
    conjunct := ← `(∀ $bs*, $μ = $measureId → $stmt)
    proof := ← `(by
      intro $[$pats]* hμ h
      subst hμ
      $(← unfoldThen x.eqDef fwd (atH := true)):tactic)
    mpId := mkIdent (mpName m.worker m.enum), binders := bs, stmt, args := as }

/-- Whether the certificate's measure is a natural number, so (→) is proved by strong induction. -/
def strongCert : SizeChange.Cert → Bool
  | .structural _ | .single _ | .sum _ | .scaled .. => true
  | _ => false

/-- The universes to apply the strong motive at: the scope's and the relations' that the relations'
    types use, in reverse order. Unapplied, a reference to the motive in a theorem's header would be
    generalized to universes of its own. -/
def motiveLevels (ms : Array Member) : TermElabM (Array (TSyntax `level)) := do
  let mut used : Array Name := #[]
  let mut added : List Name := []
  let scopeNames ← getLevelNames
  for m in ms do
    let ii ← getConstInfoInduct m.key.inductiveName
    for p in (Lean.CollectLevelParams.main ii.type {}).params do
      unless used.contains p do used := used.push p
    for p in ii.levelParams do
      unless scopeNames.contains p || added.contains p do added := added ++ [p]
  let order := ((scopeNames ++ added).filter used.contains).reverse
  order.toArray.mapM fun u => `(level| $(mkIdent u):ident)

/-- The block's (→) laws by strong induction on the measure: the motive (the members' conjuncts),
    a step theorem per member (separate declarations, so the kernel checks them apart), the
    induction, and each member's law projected from it. -/
def strongCmds (ms : Array Member) (parts : Array StrongPart) : TermElabM (Array (TSyntax `command)) := do
  let some last := parts.back? | return #[]
  let base := totalName ms[0]!.worker ms[0]!.enum
  let allId := mkIdent (base ++ `mp_all)
  let motId := mkIdent (base ++ `mp_motive)
  let mut conj : Term := last.conjunct
  for q in parts.pop.reverse do conj ← `($(q.conjunct) ∧ $conj)
  let lv ← motiveLevels ms
  let mot ← `(command| abbrev $motId:ident ($measureId:ident : Nat) : Prop := $conj)
  let motRef : Term ← if lv.isEmpty then `($motId:ident) else `($motId:ident.{$lv,*})
  let mut cmds : Array (TSyntax `command) := #[mot]
  let mut steps : Array Term := #[]
  for h : k in [:parts.size] do
    let stepId := mkIdent (base ++ Name.mkSimple s!"mp_step_{k}")
    cmds := cmds.push (← `(command| theorem $stepId:ident ($measureId:ident : Nat)
        ($ihId:ident : ∀ m, m < $measureId → $motRef m) : $(parts[k].conjunct) := $(parts[k].proof)))
    steps := steps.push (← `($stepId $measureId $ihId))
  let body ← if steps.size == 1 then pure steps[0]! else `(⟨$[$steps],*⟩)
  cmds := cmds.push (← `(command| theorem $allId:ident : ∀ $measureId:ident : Nat, $motRef $measureId :=
    fun $measureId:ident => Nat.strongRecOn (motive := $motRef) $measureId fun $measureId:ident $ihId:ident => $body))
  for h : k in [:parts.size] do
    let p := parts[k]
    let e ← andProj (← `(($allId _))) k parts.size
    cmds := cmds.push (← `(command| theorem $(p.mpId):ident $(p.binders)* : $(p.stmt) := $e $(p.args)* rfl))
  return cmds

/-- A member's commands. -/
structure MemberCmds where
  defn : TSyntax `command
  /-- (→) as a recursive theorem, unless proved by strong induction. -/
  mp : Option (TSyntax `command)
  strong : Option StrongPart
  mpr : TSyntax `command
  iff : TSyntax `command
  /-- The instances: `Decidable` for a checker (and, under `specimen.preferTotal`, its `DecOpt` that runs
      the total worker), `TotalFor` for an enumerator. -/
  inst : Array (TSyntax `command)
  recMpr : RecMpr

def memberCmds (env : Environment) (ms : Array Member) (f : Nat) (cert : SizeChange.Cert)
    (sums : Name → List (SizeSummary.Fact × Name)) (specs : Array Ident) : TermElabM MemberCmds := do
  let m := ms[f]!
  let arity (w : Name) : Nat := match ms.find? (·.worker == w) with
    | some m => m.inputs.length + (if m.enum then 1 else 0)
    | none => 0
  let x ← memberStx m
  let items ← m.rules.zipIdx.mapM fun (r, i) => do
    let r := freshen env i r
    let steps := hoistChecks env m.inputs r.steps
    let steps ← if m.enum then pure steps else inferThenMatch (sinkConstSearches steps)
    pure (i, steps, r.outs)
  let (dv, sizeLemmas) := boundedSearches sums items
  let trees := build env (specimen.totalShare.get (← getOptions)) dv items
  let body ← treesBody env m.enum dv trees m.weights
  let stmt ← `($(x.call) → $(x.rhs))
  let (dec, sized, decBy) ← decreasingTactics specs sizeLemmas
  let strong := strongCert cert
  let proof ← if strong then pure none else do
    let fwd ← fwdTrees arity m.enum dv (m.rules.toArray.map (·.ctor)) trees
    some <$> `(tacticSeq|
      intro h
      $(← unfoldThen x.eqDef fwd (atH := true)):tactic)
  let (defn, mp) ← workerCmds ms f x cert body stmt proof decBy
  let sp ← if strong then some <$> strongPart arity ms f x cert dv trees stmt dec sized else pure none
  let (mpr, cases) ← mprCmd arity m x dv trees items !(cert matches .none)
  let hk : Ident := ⟨(← `(hk)).raw⟩
  return { defn, mp, strong := sp, mpr, iff := ← iffCmd m x, inst := ← instCmd m x,
           recMpr := { rel := m.key.inductiveName, enum := m.enum, args := m.args, inputs := m.inputs,
                       outputs := m.outputs.map (·.1), total := totalName m.worker m.enum,
                       mpr := mprName m.worker m.enum, kont := kontId, hk, cases } }

/-- The block's definitions, laws and instances, with the certificate `cert`. -/
def blockCmds (env : Environment) (ms : Array Member) (cert : SizeChange.Cert)
    (sums : Name → List (SizeSummary.Fact × Name) := fun _ => []) (instKind : AttributeKind := .global) :
    TermElabM BlockCmds := do
  let specs := sizeOfSpecs env ms
  let mut once := []
  if specimen.totalOnce.get (← getOptions) then
    for m in ms do
      if m.enum && (← onceDetermined m.key.inductiveName m.key.outputIndices) then once := once ++ [m.worker]
    for m in ms do
      if m.enum then
        let ds ← Specimen.Fundep.depsOf m.key.inductiveName
        logInfo m!"totalOnce: {m.key.inductiveName}{m.key.outputIndices} {if once.contains m.worker then "once" else "-"}; deps {ds.map fun d => (d.determinants, d.dependents)}"
  totalOnceWorkers.set once
  let mut cs : Array MemberCmds := #[]
  for f in [:ms.size] do
    cs := cs.push (← memberCmds env ms f cert sums specs)
  let block (cs : Array (TSyntax `command)) : TermElabM (Array (TSyntax `command)) := do
    if cs.size > 1 then return #[← `(command| mutual $cs* end)] else return cs
  -- Enumerators first: a structural block's `brecOn` motive takes its universe from the first
  -- definition, and a program's type is in `Type 1`.
  let defs := ((cs.zip ms).filter (·.2.enum) ++ (cs.zip ms).filter (!·.2.enum)).map (·.1.defn)
  let laws ← if strongCert cert then strongCmds ms (cs.filterMap (·.strong)) else block (cs.filterMap (·.mp))
  return { pre := (← block defs) ++ laws, mprs := ← block (cs.map (·.mpr)),
           post := cs.map (·.iff) ++ cs.flatMap (·.inst.map (setInstanceVisibility · instKind)), recs := cs.map (·.recMpr) }

def constLevels (n : Name) : MetaM (List Level) :=
  return (← getConstInfo n).levelParams.map Level.param

/-- An enumerator's (←) statement at `ins` and `outs`: `k` gets its monad's binders (with
    `LawfulHolds`), the predicate `kont`, `hk : kont outs`, and the goal `Holds (total ins) kont`. -/
def withEnumGoal {α : Type} (total : Name) (ins outs : Array Expr)
    (k : Array Expr → Expr → Expr → Expr → MetaM α) : MetaM α := do
  let wc := Lean.mkConst total (← constLevels total)
  forallBoundedTelescope (← inferType wc) (some 4) fun gs _ => do
    -- built by hand at the outputs' universe: `mkAppM` would look for a global `LawfulHolds` instance
    let w := mkAppN wc (gs ++ ins)
    let outTy := (← inferType w).appArg!
    let u := (← getLevel outTy).dec.getD Level.zero
    let lhTy := mkAppN (Lean.mkConst ``Specimen.LawfulHolds [u, u]) gs
    withLocalDecl `inst .instImplicit lhTy fun lh => do
      withLocalDeclD `kont (← mkArrow outTy (mkSort .zero)) fun kont => do
        let tup ← outs.pop.foldrM (fun a acc => mkAppM ``Prod.mk #[a, acc]) outs.back!
        withLocalDeclD `hk (mkApp kont tup) fun hk => do
          let goal := mkAppN (Lean.mkConst ``Specimen.LawfulHolds.Holds [u, u]) ((gs.push lh) ++ #[outTy, w, kont])
          k (gs.push lh) kont hk goal

/-- Adds the recursor's motive for each relation of the group, over the parameters: the conjunction
    of its members' (←) statements (`True` if it has none). Returns the motives' values. -/
def addRecMotives (rd : Array RecMpr) (group : List Name) (ii : InductiveVal) (names : List Name)
    (params : Array Expr) : MetaM (Array Expr) := do
  let lvls := ii.levelParams.map Level.param
  let mut motVals : Array Expr := #[]
  for (r, k) in group.zipIdx do
    let rii ← getConstInfoInduct r
    let rTy ← instantiateForall rii.type params
    let mot ← forallTelescope rTy fun idx _ => do
      let args := params ++ idx
      withLocalDeclD `h (mkAppN (Lean.mkConst r lvls) args) fun h => do
        let mut stmts : Array Expr := #[]
        for m in rd do
          unless m.rel == r do continue
          let ins := m.inputs.toArray.map fun n => args[m.args.idxOf n]!
          if m.enum then
            let outs := m.outputs.toArray.map fun n => args[m.args.idxOf n]!
            stmts := stmts.push (← withEnumGoal m.total ins outs fun gs kont hk goal =>
              mkForallFVars (gs ++ #[kont, hk]) goal)
          else
            let w := mkAppN (Lean.mkConst m.total (← constLevels m.total)) ins
            stmts := stmts.push (← mkEq w (Lean.mkConst ``Bool.true))
        let conj ← if stmts.isEmpty then pure (Lean.mkConst ``True) else
          stmts.pop.foldrM (fun a acc => mkAppM ``And #[a, acc]) stmts.back!
        mkLambdaFVars (idx.push h) conj
    motVals := motVals.push mot
    addDecl (.defnDecl
      { name := names[k]!, levelParams := ii.levelParams, type := ← mkForallFVars params (← inferType mot),
        value := ← mkLambdaFVars params mot, hints := .abbrev, safety := .safe })
  return motVals

/-- How many of a constructor's fields are derivations of the group's relations: its induction
    hypotheses. -/
def ihRels (group : List Name) (ctor : ConstructorVal) : MetaM (Array Name) :=
  forallTelescopeReducing ctor.type fun xs _ => do
    let mut rs := #[]
    for x in xs.extract ctor.numParams xs.size do
      let t ← whnfR (← inferType x)
      if let some c := t.getAppFn.constName? then
        if group.contains c then rs := rs.push c
    pure rs

/-- The proof of constructor `ci`'s minor premise: introduce its fields (named as the members'
    scripts name them) and induction hypotheses, split the hypotheses' conjunctions, then run each
    member's script on its conjunct. -/
def recCaseTactic (members : Array RecMpr) (ctor : ConstructorVal) (ci : Nat) (ihConjuncts : Array Nat) :
    TermElabM (TSyntax `tactic) := do
  let nIH := ihConjuncts.size
  let mut fieldNames : Array (Option Name) := Array.replicate ctor.numFields none
  for m in members do
    -- a case's names cover the constructor's parameters too
    for (n, fi) in ((m.cases[ci]?.map (·.names)).getD [] |>.drop ctor.numParams).zipIdx do
      if let some v := n then fieldNames := fieldNames.set! fi (some v)
  let mut intros : Array Term := #[]
  for n in fieldNames do
    intros := intros.push (← match n with
      | some v => `($(mkIdent v):ident)
      | none => `(_))
  let ihs := (Array.range nIH).map fun t => mkIdent (Name.mkSimple s!"ih_{t}")
  intros := intros ++ ihs.map (⟨·.raw⟩)
  let mut tacs : Array (TSyntax `tactic) := #[]
  unless intros.isEmpty do tacs := tacs.push (← `(tactic| intro $[$intros]*))
  -- An induction hypothesis states its relation's members' laws, one conjunct each: split it into
  -- all of them, since a premise may need any member's.
  for h : t in [:ihs.size] do
    let ihn := ihs[t]
    let k := ihConjuncts[t]!
    if k ≥ 2 then
      let parts := (Array.range k).map fun i => mkIdent (Name.mkSimple s!"ih_{t}_{i}")
      let pats ← parts.mapM fun p => `(Lean.Parser.Tactic.rcasesPatLo| $p:ident)
      tacs := tacs.push (← `(tactic| obtain ⟨$[$pats],*⟩ := $ihn:ident))
      for p in parts do
        tacs := tacs.push (← `(tactic| (try simp only [and_imp] at $p:ident)))
    else
      tacs := tacs.push (← `(tactic| (try simp only [and_imp] at $ihn:ident)))
  let one (m : RecMpr) : TermElabM (TSyntax `tactic) := do
    let some c := m.cases[ci]? | `(tactic| fail "no case")
    if m.enum then `(tactic| (intro _ _ _ _ _ $(m.kont):ident $(m.hk):ident; $(c.script):tactic))
    else pure c.script
  if members.isEmpty then
    tacs := tacs.push (← `(tactic| trivial))
  else if members.size == 1 then
    tacs := tacs.push (← one members[0]!)
  else
    let holes ← members.mapM fun _ => `(?_)
    tacs := tacs.push (← `(tactic| refine ⟨$[$holes],*⟩))
    for m in members do
      tacs := tacs.push (← `(tactic| next => $(← one m):tactic))
  `(tactic| ($[$tacs]*))

/-- Proves each constructor's minor premise as a theorem `base.mpr_case_j`, over the parameters.
    Returns their names, in the recursor's order. -/
def addRecCases (rd : Array RecMpr) (group : List Name) (ii : InductiveVal) (base : Name)
    (minorTys : Array Expr) (params : Array Expr) : TermElabM (Array Name) := do
  -- Each constructor's case, as a closed statement over the parameters, with its script.
  let mut jobs : Array (Name × Name × Expr × TSyntax `tactic) := #[]
  let mut j := 0
  for r in group do
    let rii ← getConstInfoInduct r
    let members := rd.filter (·.rel == r)
    for h : ci in [:rii.ctors.length] do
      let ctor ← getConstInfoCtor rii.ctors[ci]
      let ihConjuncts := (← ihRels group ctor).map fun r => (rd.filter (·.rel == r)).size
      let stx ← recCaseTactic members ctor ci ihConjuncts
      jobs := jobs.push (base ++ Name.mkSimple s!"mpr_case_{j}", ctor.name, ← mkForallFVars params minorTys[j]!, stx)
      j := j + 1
  -- A case's proof: its script on the statement, under the parameters.
  let prove (type : Expr) (stx : TSyntax `tactic) : TermElabM Expr :=
    forallBoundedTelescope type params.size fun ps body => do
      let mvar ← mkFreshExprSyntheticOpaqueMVar body
      Term.runTactic mvar.mvarId! stx .term
      mkLambdaFVars ps (← instantiateMVars mvar)
  let report (k : Nat) (ctor : Name) (dt : Nat) (failed : Option String) : IO Unit := do
    match failed with
    | some e => timerLog s!"    mprByRec case {k} {ctor}: FAILED after {dt} ms: {e}"
    | none => if dt ≥ 500 then timerLog s!"    mprByRec case {k} {ctor}: {dt} ms"
  let mut values : Array Expr := #[]
  if specimen.parallelRecCases.get (← getOptions) then
    -- The cases are independent: each in a task of its own, its messages kept to log here, so
    -- that the caller's error count sees them.
    let mut tasks := #[]
    for (_, _, type, stx) in jobs do
      let act ← Core.wrapAsync (cancelTk? := none) fun (_ : Unit) => do
        modify fun st => { st with messages := {} }
        let t0 ← IO.monoMsNow
        let v ← (prove type stx).run'.run'
        return (v, (← get).messages, (← IO.monoMsNow) - t0)
      tasks := tasks.push (← (act ()).asTask)
    for h : k in [:tasks.size] do
      let (_, ctor, _, _) := jobs[k]!
      match ← IO.wait tasks[k] with
      | .ok (v, msgs, dt) =>
        report k ctor dt none
        modifyThe Core.State fun st => { st with messages := st.messages ++ msgs }
        values := values.push v
      | .error e =>
        report k ctor 0 (some (← e.toMessageData.toString))
        throw e
  else
    for h : k in [:jobs.size] do
      let (_, ctor, type, stx) := jobs[k]
      let t0 ← IO.monoMsNow
      let v ← try prove type stx
        catch e =>
          report k ctor ((← IO.monoMsNow) - t0) (some (← e.toMessageData.toString)); throw e
      report k ctor ((← IO.monoMsNow) - t0) none
      values := values.push v
  for h : k in [:jobs.size] do
    let (name, _, type, _) := jobs[k]
    addDecl (.thmDecl { name, levelParams := ii.levelParams, type, value := values[k]! })
  return jobs.map (·.1)

/-- Adds member `m`'s (←) law: the recursor at the motives and minor premises, projected to `m`'s
    conjunct. -/
def addRecLaw (rd : Array RecMpr) (m : RecMpr) (ii : InductiveVal) (recLvls : List Level)
    (params motives minors : Array Expr) : MetaM Unit := do
  let lvls := ii.levelParams.map Level.param
  let rii ← getConstInfoInduct m.rel
  let members := rd.filter (·.rel == m.rel)
  let some p := members.findIdx? (·.mpr == m.mpr) | return
  forallTelescope (← instantiateForall rii.type params) fun idx _ => do
    let args := params ++ idx
    withLocalDeclD `hr (mkAppN (Lean.mkConst m.rel lvls) args) fun hr => do
      let mut e := mkAppN (Lean.mkConst (m.rel ++ `rec) recLvls) (params ++ motives ++ minors ++ idx ++ #[hr])
      let mut q := p
      let mut c := members.size
      while c > 1 do
        if q == 0 then
          e ← mkAppM ``And.left #[e]; c := 1
        else
          e ← mkAppM ``And.right #[e]; q := q - 1; c := c - 1
      let ins := m.inputs.toArray.map fun n => args[m.args.idxOf n]!
      let outs := m.outputs.toArray.map fun n => args[m.args.idxOf n]!
      let pre := params.filter fun x => !ins.contains x && !outs.contains x
      if m.enum then
        withEnumGoal m.total ins outs fun gs kont hk _ => do
          let v := mkAppN e (gs ++ #[kont, hk])
          let xs := gs ++ pre ++ ins ++ #[kont] ++ outs ++ #[hr, hk]
          let type ← mkForallFVars xs (← inferType v)
          let value ← mkLambdaFVars xs v
          addDecl (.thmDecl { name := m.mpr, levelParams := ii.levelParams, type, value })
      else
        let xs := pre ++ ins ++ outs ++ #[hr]
        let goal ← mkEq (mkAppN (Lean.mkConst m.total (← constLevels m.total)) ins) (Lean.mkConst ``Bool.true)
        let type ← mkForallFVars xs goal
        let value ← mkLambdaFVars xs e
        addDecl (.thmDecl { name := m.mpr, levelParams := ii.levelParams, type, value })

/-- The block's (←) laws through its relations' recursor, when they form one mutual group: a motive
    per relation, a theorem per constructor, and each member's law the recursor projected. Unlike
    structural recursion on the derivation, each constructor's proof is checked on its own. `base`
    names the new declarations. Returns whether it applies. -/
def mprByRec (rd : Array RecMpr) (base : Name) : TermElabM Bool := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let rd := rd.map fun m =>
    { m with total := if env.contains (ns ++ m.total) then ns ++ m.total else m.total, mpr := ns ++ m.mpr }
  let base := ns ++ base
  let rels := rd.toList.map (·.rel) |>.eraseDups
  let some r0 := rels.head? | return false
  let ii ← getConstInfoInduct r0
  let group := ii.all
  unless rels.all group.contains do return false
  let recName := r0 ++ `rec
  let some (.recInfo ri) := env.find? recName | return false
  -- a worker with an instance argument its relation does not take (`[DecidableEq α]`) has a law
  -- the motive cannot state; an enumerator's monad instances are bound by the motive
  for m in rd do
    let some ci := env.find? m.total | return false
    let inst ← forallTelescopeReducing ci.type fun xs _ =>
      (xs.extract (if m.enum then 4 else 0) xs.size).anyM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit
    if inst then return false
  let lvls := ii.levelParams.map Level.param
  let recLvls := if ri.levelParams.length > ii.levelParams.length then Level.zero :: lvls else lvls
  let motiveNames := (List.range group.length).map fun k => base ++ Name.mkSimple s!"mpr_motive_{k}"
  forallBoundedTelescope ii.type ii.numParams fun params _ => do
    let motVals ← addRecMotives rd group ii motiveNames params
    -- the minor premises' types at the motives' values, so that they state the members' laws; they
    -- mention only the parameters
    let recTy ← inferType (mkAppN (Lean.mkConst recName recLvls) (params ++ motVals))
    let minorTys ← forallBoundedTelescope recTy ri.numMinors fun minors _ =>
      minors.mapM fun x => do Core.betaReduce (← inferType x)
    let minorNames ← addRecCases rd group ii base minorTys params
    let motives := motiveNames.toArray.map fun n => mkAppN (Lean.mkConst n lvls) params
    let minors := minorNames.map fun n => mkAppN (Lean.mkConst n lvls) params
    for m in rd do
      addRecLaw rd m ii recLvls params motives minors
    return true

partial def namedTelescope {α} (ty : Expr) (names : List Name) (k : Array Expr → TermElabM α)
    (acc : Array Expr := #[]) : TermElabM α := do
  match ← whnf ty with
  | .forallE _ d b bi =>
    let n := names.getD acc.size (Name.mkSimple s!"arg_{acc.size}")
    withLocalDecl n bi d fun x => namedTelescope (b.instantiate1 x) names k (acc.push x)
  | _ => k acc

/-- A mode's arguments, inputs, outputs with their types, and the inputs' binders, and its outputs'
    universe (their tuple's: `Type l`); or why it has none (a proposition or type output). -/
def modeBinders (key : SpecKey) (argNames : List Name) :
    TermElabM (Except String (List Name × List Name × List (Name × Term) ×
      Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × List Bool × List Name × Level)) := do
  let indInfo ← getConstInfoInduct key.inductiveName
  namedTelescope indInfo.type argNames fun xs => do
    let mut outLevel : Level := Level.zero
    let mut binders := #[]
    let mut args := []
    let mut inputs := []
    let mut outputs := []
    let mut recs := []
    let mut types := []
    for h : i in [:xs.size] do
      let x := xs[i]
      let ty ← inferType x
      let n ← x.fvarId!.getUserName
      args := args ++ [n]
      if key.outputIndices.contains i then
        if ty.isSort then return .error "produces a type"
        outLevel := mkLevelMax' outLevel (← getLevel ty).dec.get!
        outputs := outputs ++ [(n, ← PrettyPrinter.delab ty)]
        continue
      inputs := inputs ++ [n]
      let isRec ← match (← whnf ty).getAppFn with
        | .const c _ => do
          match (← getEnv).find? c with
          | some (.inductInfo i) => pure (i.isRec || i.isNested)
          | _ => pure false
        | _ => pure false
      recs := recs ++ [isRec]
      if ty.isSort then
        -- a type parameter, with the equality the checks on its values need
        if ty.isProp then return .error "has a proposition parameter"
        types := types ++ [n]
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| [DecidableEq $(mkIdent n)]))
      else
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent n) : $(← PrettyPrinter.delab ty))))
    return .ok (args, inputs, outputs, binders, recs, types, outLevel.normalize)

/-- An `AllValues` instance for the finite type `n` (`Specimen.isFiniteType`), after those of its
    fields' types, unless it has one: each constructor applied to every value of its fields. -/
partial def allValuesCmds (n : Name) (seen : List Name := []) :
    TermElabM (Array (TSyntax `command)) := do
  if n == ``Bool || seen.contains n then return #[]
  if (← Meta.synthInstance? (← mkAppM ``Specimen.AllValues #[.const n []])).isSome then return #[]
  let some (.inductInfo ii) := (← getEnv).find? n | return #[]
  let mut cmds : Array (TSyntax `command) := #[]
  let mut parts : Array Term := #[]
  for c in ii.ctors do
    let ci ← getConstInfoCtor c
    let fields ← forallTelescopeReducing ci.type fun xs _ => xs.toList.mapM fun x => do
      match ← whnf (← inferType x) with
      | .const m [] => pure m
      | _ => throwError "DeriveTotal: {n} is not finite"
    for m in fields do cmds := cmds ++ (← allValuesCmds m (n :: seen))
    let vars := fields.zipIdx.map fun (_, i) => mkIdent (Name.mkSimple s!"a{i}")
    let mut t : Term ← `([$(mkIdent c) $(vars.toArray)*])
    for (m, i) in fields.zipIdx.reverse do
      t ← `((Specimen.AllValues.all (α := $(mkIdent m))).flatMap fun $(mkIdent (Name.mkSimple s!"a{i}")):ident => $t)
    parts := parts.push t
  let mut all : Term ← `([])
  for p in parts.reverse do all ← `($p ++ $all)
  cmds := cmds.push (← `(command| instance : Specimen.AllValues $(mkIdent n) :=
    ⟨$all, fun x => by cases x <;> simp [Specimen.AllValues.complete]⟩))
  return cmds

/-- Each rule's weight in an enumerator's total program, as its generator weighs it: a recursive
    rule at size `specimen.totalWeightSize`, a base rule at `0`. At least `1`, so that every rule
    stays reachable. -/
def ruleWeights (key : SpecKey) (indSched : InductiveSchedule) (rules : List Rule) : TermElabM (Array Nat) := do
  let size := specimen.totalWeightSize.get (← getOptions)
  let wf ← Scoring.getActiveWeightFn
  let md ← Scoring.getActiveWeightModifier
  let bundle ← Scoring.getActiveScorerBundle
  let isRecStep : ScheduleStep → Bool := fun
    | .Check (.Rec ..) _ | .Check (.MutRec ..) _ | .SuchThat _ (.Rec ..) _ | .SuchThat _ (.MutRec ..) _ => true
    | _ => false
  let recs := rules.map fun r => r.steps.any isRecStep
  let numRec := (recs.filter id).length
  let numBase := rules.length - numRec
  return (rules.zip recs).toArray.map fun (r, isRec) =>
    let badness := match indSched.ctorStats.find? (·.1 == r.ctor) with
      | some (_, _, _, sc) => Scoring.scaleBadness (bundle.scoreBadness sc)
      | none => 0
    let sz := if isRec then size else 0
    let nrc := Schedules.countSizeConsumingCalls key.inductiveName r.steps
    let base := wf.fn r.ctor key.outputIndices .Generator badness isRec sz numBase numRec nrc
    let w := match md with
      | some e => e.fn base r.ctor key.outputIndices .Generator badness isRec sz numBase numRec nrc
      | none => base
    max 1 w

/-- Logs `msg` under `specimen.reportTotal`. -/
def report (msg : MessageData) : CommandElabM Unit := do
  if specimen.reportTotal.get (← getOptions) then logInfo msg

def modeName (key : SpecKey) : MessageData := m!"{key.inductiveName}{key.outputIndices}"

def sortName (enum : Bool) : String := if enum then "enumerator" else "checker"

/-- The component's checkers and enumerators that may get total workers, with their rules and
    binders. Under `specimen.preferTotal` a generator's mode is read as an enumerator's: the same
    program, whose `TotalFor` callers draw from. -/
def collectMembers (comp : Array (SpecKey × Name × InductiveSchedule))
    (siblings : List (Name × List Nat × Name × DeriveSort)) : CommandElabM (Array Member) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let mut ms : Array Member := #[]
  for (key, w, indSched) in comp do
    let gen := key.deriveSort == .Generator && specimen.preferTotal.get (← getOptions)
    let enum := key.deriveSort == .Enumerator || gen
    if !(enum || key.deriveSort == .Checker) || indSched.alreadyExists then continue
    -- a mode that already has a total producer, from its enumerator say
    if gen then
      if ← liftTermElabM (Specimen.hasTotalInstance { key with deriveSort := .Enumerator }) then continue
    -- derived already, on demand for an earlier component
    if env.contains (ns ++ lawName w enum) || env.contains (lawName w enum) then continue
    -- a relation that is a definition (`LT.lt`) is derived through what it unfolds to
    let some (.inductInfo indInfo) := env.find? key.inductiveName | continue
    -- An enumerator's values live in its monad `Gₘ : Type → Type`: a relation over `Sort u` (`Eq`)
    -- cannot have one.
    if enum then
      let sortParam ← liftTermElabM <| forallTelescopeReducing indInfo.type fun xs _ => xs.anyM fun x => do
        match ← whnf (← inferType x) with
        | .sort l => return !(l.isSucc || l.isNeverZero)
        | _ => return false
      if sortParam then
        report m!"{modeName key}: no total {sortName enum} (a type parameter in `Sort u`, not `Type u`)"; continue
    let rewrite (steps : List ScheduleStep) := (rewriteMutualCalls steps siblings).map fun
      | .Check (.Rec _ args) pol => .Check (.Rec w args) pol
      | .SuchThat vs (.Rec _ args) ps => .SuchThat vs (.Rec w args) ps
      | other => other
    let byCtor := (indSched.baseSchedules ++ indSched.recSchedules).map fun (c, (st, sort)) =>
      let outs := match sort with | .ProducerSchedule _ conc => conc | _ => []
      ({ ctor := c, steps := rewrite st, outs } : Rule)
    let some rules := indInfo.ctors.mapM (fun c => (byCtor.find? (·.ctor == c)))
      | report m!"{modeName key}: no total {sortName enum} (a constructor has no schedule)"; continue
    match ← liftTermElabM (modeBinders key indSched.argNames) with
    | .error why => report m!"{modeName key}: no total {sortName enum} ({why})"
    | .ok (args, inputs, outputs, binders, recInputs, types, outLevel) =>
      let weights ← if enum then liftTermElabM (ruleWeights key indSched rules) else pure #[]
      ms := ms.push { key, worker := w, enum, args, inputs, outputs, binders, recInputs, types, rules, outLevel, weights }
  return ms

/-- The finite types the members draw values of, with their `AllValues` instances elaborated. -/
def finiteTypes (ms : Array Member) (attrKind : AttributeKind := .global) : CommandElabM (List Name) := do
  let mut finite : List Name := []
  for m in ms do
    for r in m.rules do
      for st in r.steps do
        if let .Unconstrained _ (.NonRec (n, [])) _ := st then
          if !finite.contains n && (← liftTermElabM (Specimen.isFiniteType n)) then
            finite := n :: finite
            for c in ← liftTermElabM (allValuesCmds n) do
              try elabCommand (setInstanceVisibility c attrKind) catch e => logError e.toMessageData
  return finite

/-- The members left once those with an unsupported step, and those that call them, are dropped. -/
def dropUnsupported (ms : Array Member) (finite : List Name) : CommandElabM (Array Member) := do
  let mut ms := ms
  let mut changed := true
  while changed do
    changed := false
    let block := ms.toList.map fun m => (m.worker, m.enum)
    for m in ms do
      let why := m.rules.findSome? fun r => (r.steps.findSome? (unsupported block finite)).map
        (s!"{r.ctor.componentsRev.head!}: " ++ ·)
      if let some why := why then
        report m!"{modeName m.key}: no total {sortName m.enum} ({why})"
        ms := ms.filter (·.worker != m.worker)
        changed := true
        break
  return ms

/-- The size summaries (`SizeSummary`) of the relations searched for a value a later recursive call
    takes, their lemmas proved. -/
def sizeSummaries (ms : Array Member) : CommandElabM (Std.HashMap Name (List (SizeSummary.Fact × Name))) := do
  let mut sums := {}
  for m in ms do
    for r in m.rules do
      for (st, j) in r.steps.zipIdx do
        let .SuchThat [(v, _)] (.NonRec (rel, _)) _ := st | continue
        if sums.contains rel || rel == ``Eq then continue
        unless usedLater r.steps j v && (← liftTermElabM (isInductive rel)) do continue
        sums := sums.insert rel (← SizeSummary.proveFacts rel)
  return sums

def blockNames (ms : Array Member) : List MessageData := ms.toList.map (modeName ·.key)

/-- The termination certificates to try, cheapest first; `none` (reported) when there is none. -/
def candidateCerts (env : Environment) (ms : Array Member) (sums : Name → List (SizeSummary.Fact × Name)) :
    CommandElabM (Option (List SizeChange.Cert)) := do
  let depth := 2
  let calls := blockCalls env ms depth fun r => (sums r).map (·.1)
  if calls.isEmpty then return some [.none]
  if SizeChange.terminates depth calls == some false then
    report m!"{blockNames ms}: no total workers (by size change, some loop of calls decreases no input: \
      the recursion is bounded by no input{if ms.any (·.enum) then ", as for an unbounded output" else ""})"
    return none
  let arity := ms.map (·.inputs.length)
  let singles := SizeChange.singles arity calls
  -- structural recursion only on parts (a searched value no larger is not one), and only on inputs
  -- of recursive types (the others have no `brecOn`)
  let structural := (SizeChange.singles arity (blockCalls env ms depth)).filter fun c =>
    (List.range ms.size).all fun f => ms[f]!.recInputs.getD c[f]! false
  let scaled := (SizeChange.scaledCerts arity calls).map fun (c, r, k) => SizeChange.Cert.scaled c r k
  let certs := structural.map .structural ++ singles.map .single ++ scaled ++
    ((SizeChange.sumCert arity calls).map .sum).toList ++
    ((SizeChange.lexCert arity calls).map .lex).toList
  if certs.isEmpty then
    report m!"{blockNames ms}: no total workers (terminates by size change, but no sum or lexicographic measure of the inputs decreases)"
    return none
  return some certs

def errorCount (s : Command.State) : Nat := (s.messages.toList.filter (·.severity == .error)).length

def elabLogging (c : TSyntax `command) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  try elabCommand c catch e => logError e.toMessageData
  let dt := (← IO.monoMsNow) - t0
  if dt ≥ 500 then
    timerLog s!"    totalcmd {dt} ms {(toString c.raw.prettyPrint).replace "\n" " " |>.take 140}"

/-- Tries `mprByRec`; on failure (thrown or logged) restores the state and returns `false`. -/
def tryMprByRec (recs : Array RecMpr) (base : Name) : CommandElabM Bool := do
  let s ← get
  try
    let applies ← liftTermElabM (mprByRec recs base)
    if applies && errorCount (← get) == errorCount s then return true
    let errs := ((← get).messages.toList.filter (·.severity == .error)).drop (errorCount s)
    timerLog s!"   mprByRec: applies {applies}, {errs.length} errors: {"\n---\n".intercalate (← errs.mapM (·.data.toString))}"
  catch e =>
    timerLog s!"   mprByRec threw: {← e.toMessageData.toString}"
  set s
  return false

/-- Elaborates a block's commands, its (←) laws through the recursor when that works. -/
def elabBlock (ms : Array Member) (blk : BlockCmds) (recursive : Bool) : CommandElabM Unit := do
  -- `autoImplicit` binds a universe-polymorphic relation's levels as the binders mention them; the
  -- relations' universes are declared for the motives, which no binder binds them in
  let opts (o : Options) : Options :=
    ((o.setBool `Elab.async false).setBool `autoImplicit true).setBool `relaxedAutoImplicit true
  let lvlNames ← ms.toList.foldlM (init := ([] : List Name)) fun acc m => do
    return acc ++ ((← getConstInfoInduct m.key.inductiveName).levelParams.filter (!acc.contains ·))
  let scope (sc : Scope) : Scope :=
    { sc with opts := opts sc.opts, levelNames := sc.levelNames ++ lvlNames.filter (!sc.levelNames.contains ·) }
  withScope scope do
    let t0 ← IO.monoMsNow
    let before := errorCount (← get)
    for c in blk.pre do elabLogging c
    let t1 ← IO.monoMsNow
    -- Laws about workers Lean rejected cannot be proved: the certificate has failed already.
    if errorCount (← get) > before then
      timerLog s!"   elabBlock {ms.size} members: pre {t1 - t0} ms ({blk.pre.size} cmds) failed; laws skipped"
      return
    let byRec ← if recursive then tryMprByRec blk.recs (ms[0]!.worker ++ `total) else pure false
    let t2 ← IO.monoMsNow
    unless byRec do
      for c in blk.mprs do elabLogging c
    let t3 ← IO.monoMsNow
    for c in blk.post do elabLogging c
    timerLog s!"   elabBlock {ms.size} members: pre {t1 - t0} ms ({blk.pre.size} cmds), mprByRec {t2 - t1} ms ({byRec}), mprs {t3 - t2} ms ({blk.mprs.size}), post {(← IO.monoMsNow) - t3} ms ({blk.post.size})"

/-- Records the block's total workers as derived, visible as the `derive_mutual` (`attrKind`) is. -/
def recordTotals (ms : Array Member) (attrKind : AttributeKind := .global) : CommandElabM Unit := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let visibility := Specimen.WorkerVisibility.ofAttrKind attrKind ns (← getMainModule)
  for m in ms do
    let t := totalName m.worker m.enum
    let t := if env.contains (ns ++ t) then ns ++ t else t
    modifyEnv (Specimen.specimenTotalWorkerExt.addEntry · (t,
      { sort := if m.enum then .Enumerator else .Checker, rel := m.key.inductiveName,
        outs := if m.enum then m.key.outputIndices else [], visibility }))

/-- Errors that do not depend on the certificate (only the termination proofs do), so that trying the
    next one would fail alike. -/
def certIndependent (msg : String) : Bool :=
  msg.startsWith "failed to synthesize" || msg.startsWith "Tactic `rfl` failed" ||
    msg.startsWith "Tactic `contradiction` failed" || msg.startsWith "Tactic failed on all goals" ||
    msg.startsWith "Tactic `assumption` failed"

/-- A rejection that is a real property of the relation, not a bug in the emitted worker or its proofs:
    the mode searches an unbounded type, so no `TotalFor` or `Decidable` instance exists to find
    (`failed to synthesize`), or Lean finds no termination argument. A failing tactic in a law's proof
    script is not one of these: it is not `expectedFallback`, though it is `certIndependent`. -/
def expectedFallback (msg : String) : Bool :=
  msg.startsWith "failed to synthesize" || (msg.splitOn "termination").length > 1 ||
    (msg.splitOn "structural recursion").length > 1

/-- Derive the total workers of a component's checkers and enumerators that can have them
    (`specimen.emitTotal`). `comp` is the component, each key with its worker's name and schedule;
    `siblings` its call rewriting, as the fuelled workers' code uses it. Each candidate certificate
    is tried in turn, the state restored after each that fails. -/
def deriveTotals (comp : Array (SpecKey × Name × InductiveSchedule))
    (siblings : List (Name × List Nat × Name × DeriveSort)) (attrKind : AttributeKind := .global) :
    CommandElabM Unit := do
  let ms ← collectMembers comp siblings
  -- The `AllValues` instances and size summaries are declared for the candidates: with no total
  -- workers (or an error declaring them, which falls back too) they are rolled back with them.
  let outer ← get
  let fallBack (why : MessageData) : CommandElabM Unit := do
    set outer
    report m!"{blockNames ms}: no total workers ({why})"
  let prepared ← try
      let ms ← dropUnsupported ms (← finiteTypes ms attrKind)
      if ms.isEmpty then pure none
      else pure (some (ms, ← sizeSummaries ms))
    catch e => fallBack e.toMessageData; return
  if errorCount (← get) > errorCount outer then
    let errs := ((← get).messages.toList.filter (·.severity == .error)).drop (errorCount outer)
    fallBack m!"declaring its finite types' values or its size summaries failed: \
      {"; ".intercalate (← errs.mapM (·.data.toString))}"
    return
  let some (ms, sumMap) := prepared | set outer; return
  let sums (r : Name) : List (SizeSummary.Fact × Name) := sumMap.getD r []
  let env ← getEnv
  let some certs ← candidateCerts env ms sums | set outer; return
  let ns ← getCurrNamespace
  let saved ← get
  let mut why : Array String := #[]
  timerLog s!"   deriveTotals {ms.size} members, {certs.length} candidate certs"
  for cert in certs do
    timerLog s!"   cert {certString ms cert}"
    let blk ← liftTermElabM (blockCmds env ms cert sums attrKind)
    elabBlock ms blk !(cert matches .none)
    let env' ← getEnv
    let errs := ((← get).messages.toList.filter (·.severity == .error)).drop (errorCount saved)
    if errs.isEmpty && ms.all fun m =>
        env'.contains (ns ++ lawName m.worker m.enum) || env'.contains (lawName m.worker m.enum) then
      recordTotals ms attrKind
      report m!"{blockNames ms}: total ({certString ms cert})"
      return
    let msgs ← errs.mapM (·.data.toString)
    timerLog s!"   cert failed: {"\n---\n".intercalate msgs}"
    why := why ++ (msgs.take 3).toArray
    set saved
    if msgs.any certIndependent then break
  let reason := m!"Lean rejected every candidate: {("; ".intercalate why.toList).take 600}"
  fallBack reason
  -- Silent by default would turn total workers back into fuelled ones without a word, when the
  -- emitted worker or its proof script is wrong. But some rejections are expected (`expectedFallback`:
  -- an unbounded type searched, or no termination argument). Those stay under `specimen.reportTotal`;
  -- a first error of any other kind (an unknown identifier, a type mismatch, a tactic failing in a
  -- law's proof) is a bug and warns.
  if let some first := why[0]? then
    unless expectedFallback first do
      logWarning m!"specimen.emitTotal: {blockNames ms}: no total workers ({reason})"

end Specimen.DeriveTotal
