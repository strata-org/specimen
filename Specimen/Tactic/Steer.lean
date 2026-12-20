import Specimen.Tactic.Walk
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Walking towards a theorem's premises

`deriveWalk` takes steps blindly. Here the rules are run for a while to see what each does to the parts of the
state, and then followed back from what the theorem asks for. Rules are run, not read, so their results may be
function calls and their premises recursive relations.

* A state is described by its parts (`partsOf`): which constructor, how large a number, how long a list, up to 3.
* Each premise of the theorem about the state alone is a further part: false or true.
* To change a part, look in the log for the rule that has changed it that way, and for what was special about the
  states where it did; if that is missing, change that part first (`planFor`).
-/

open Lean Meta Elab Command

namespace Specimen.Tactic

/-- `l = a ++ b` as a relation, so that a known `l` can be taken apart. -/
inductive Splits {α : Type} : List α → List α → List α → Prop where
  | nil (l : List α) : Splits [] l l
  | cons (x : α) (a b l : List α) : Splits a b l → Splits (x :: a) b (x :: l)

/-! ### The walk -/

/-- A step seen: the rule, and the parts before and after. -/
structure Seen where
  rule : Nat
  before : Array Nat
  after : Array Nat

/-- How to move part `i` from `u` towards `v`: a rule, and a part that should have some value first. -/
def planFor (log : Array Seen) (i u v : Nat) : Option (Nat × Option (Nat × Nat)) := Id.run do
  -- the values of part `i` from which `v` can be reached, and the first value on the way from `u`
  let mut moves : Array (Nat × Nat) := #[]
  for s in log do
    let m := (s.before.getD i 0, s.after.getD i 0)
    if m.1 != m.2 && !moves.contains m then moves := moves.push m
  let mut frontier := #[v]; let mut known := #[v]; let mut target := none
  for _ in [0:12] do
    if target.isSome then break
    let mut next := #[]
    for x in frontier do
      for m in moves do
        if m.2 == x && !known.contains m.1 then known := known.push m.1; next := next.push m.1
        if m.2 == x && m.1 == u && target.isNone then target := some x
    frontier := next
  let some x := target | return none
  -- the rule most likely to make the move
  let mut tries : Std.HashMap Nat (Nat × Nat) := {}
  for s in log do
    if s.before.getD i 0 == u then
      let (a, b) := tries.getD s.rule (0, 0)
      tries := tries.insert s.rule (a + 1, if s.after.getD i 0 == x then b + 1 else b)
  let mut best := 0; let mut rule := 0
  for (r, (n, hits)) in tries.toList do
    if hits * 1000 / n > best || (hits > 0 && best == 0) then best := max 1 (hits * 1000 / n); rule := r
  if best ≥ 500 then return some (rule, none)
  -- what the states where it did have in common, and the others rarely have
  let here := log.filter fun s => s.rule == rule && s.before.getD i 0 == u
  let hits := here.filter fun s => s.after.getD i 0 == x
  let some first := hits[0]? | return some (rule, none)
  let mut want := none; let mut share := 600
  for j in [0:first.before.size] do
    let n := first.before.getD j 0
    if j != i && hits.all (fun s => s.before.getD j 0 == n) then
      let c := (here.filter fun s => s.before.getD j 0 == n).size * 1000 / here.size
      if c < share then share := c; want := some (j, n)
  return some (rule, want)

/-- The states visited by `steps` steps, without repeats. The last `goals` parts of a state are the theorem's premises. -/
def steeredWalk {α : Type} (start : StdGen → Option α × StdGen) (rules : Array (α → StdGen → Option α × StdGen))
    (parts : α → Array Nat) (goals : Nat) (key : α → String) (steps seed : Nat) : Array α := Id.run do
  let mut g := mkStdGen seed
  let mut seen : Std.HashSet String := {}; let mut states := #[]
  let mut log : Array Seen := #[]
  let mut plans : Std.HashMap (Nat × Nat × Nat) (Option (Nat × Option (Nat × Nat))) := {}
  let mut current : Option (α × Array Nat) := none
  let mut left := 40; let mut wander := 5; let mut blind := false
  let learning := min 2000 (steps / 4)
  for n in [0:steps] do
    match current with
    | none =>
      let (s, g1) := start g
      g := g1
      if let some w := s then
        current := some (w, parts w); left := 40; blind := !blind
        let (k, g2) := randNat g 0 10
        g := g2; wander := k
        unless seen.contains (key w) do seen := seen.insert (key w); states := states.push w
    | some (w, a) =>
      -- the rule to try first
      let mut rule := none
      let missing := (Array.range goals).filterMap fun k =>
        let i := a.size - goals + k
        if a.getD i 0 == 1 then none else some i
      if n ≥ learning && !blind && wander == 0 && !missing.isEmpty then
        let (k, g1) := randNat g 0 (missing.size - 1)
        g := g1
        let mut want := some (missing.getD k 0, 1)
        for _ in [0:6] do
          let some (i, v) := want | break
          let q := (i, a.getD i 0, v)
          let p ← match plans[q]? with
            | some p => pure p
            | none => do
              let p := planFor log i (a.getD i 0) v
              plans := plans.insert q p
              pure p
          match p with
          | none => want := none
          | some (r, pre) =>
            rule := some r
            want := pre.bind fun (j, v) => if a.getD j 0 == v then none else some (j, v)
      else wander := wander - 1
      let mut found := none
      for k in [0:40] do
        let (r, g1) := randNat g 0 (rules.size - 1)
        let r := if k < 20 then rule.getD r else r
        let (t, g2) := (rules.getD r fun _ g => (none, g)) w g1
        g := g2
        if let some t := t then found := some (r, t); break
      match found with
      | none => current := none
      | some (r, t) =>
        let b := parts t
        if log.size < 4000 then
          log := log.push { rule := r, before := a, after := b }
          if log.size % 1000 == 0 then plans := {}
        unless seen.contains (key t) do seen := seen.insert (key t); states := states.push t
        left := left - 1
        current := if left == 0 then none else some (t, b)
        if n ≥ learning && wander == 0 && goals > 0 && (Array.range goals).all (fun k => b.getD (b.size - goals + k) 0 == 1) then
          let (k, g3) := randNat g 1 10
          g := g3; wander := k
  return states

/-! ### Reading the state and the rules -/

/-- Terms giving the parts of a value of type `ty` as numbers up to 3 (99: not there), for at most `depth` levels. -/
partial def partsOf (depth : Nat) (ty : Expr) : MetaM (Array (Term → CommandElabM Term)) := do
  let ty ← whnf ty
  if ty.isConstOf ``Nat then return #[fun x => `(min $x 3)]
  if let .forallE _ d r _ := ty then
    unless d.isConstOf ``Nat && !r.hasLooseBVars && depth > 0 do return #[]
    let ps ← partsOf (depth - 1) r
    return (Array.range 4).flatMap fun k => ps.map fun p x => do p (← `($x $(quote k)))
  let some T := ty.getAppFn.constName? | return #[]
  if T == ``List then return #[fun x => `(min (List.length $x) 3)]
  let some (.inductInfo info) := (← getEnv).find? T | return #[]
  if info.numIndices != 0 || info.ctors.isEmpty then return #[]
  let single := info.ctors.length == 1
  let mut out := #[]
  unless single do
    out := out.push fun x => do
      let alts ← info.ctors.toArray.zipIdx.mapM fun (c, i) => `(Lean.Parser.Term.matchAltExpr| | $(mkCIdent c) .. => $(quote i))
      `(match $x:term with $alts:matchAlt*)
  if info.isRec || depth == 0 then return out
  for c in info.ctors do
    let t ← instantiateForall (← getConstInfo c).type ty.getAppArgs
    let fs ← forallTelescope t fun xs _ => xs.mapM inferType
    for f in fs, i in [0:fs.size] do
      if f.hasFVar then continue
      for q in ← partsOf (depth - 1) f do
        out := out.push fun x => do
          let y := mkIdent `y
          let args ← (Array.range fs.size).mapM fun k => if k == i then `($y) else `(_)
          let v ← q y
          if single then `(match $x:term with | $(mkCIdent c) $args* => $v)
          else `(match $x:term with | $(mkCIdent c) $args* => $v | _ => 99)
  return out

/-- The variables of a term, with repeats. -/
partial def occurrences : Expr → Array FVarId
  | .fvar x => #[x]
  | .app f a => occurrences f ++ occurrences a
  | _ => #[]

def repeated? (e : Expr) : Option FVarId :=
  let os := occurrences e
  os.find? fun x => (os.filter (· == x)).size > 1

/-- `e` with the first occurrence of `x` replaced by `y`. -/
partial def renameFirst (x : FVarId) (y : Expr) : Expr → Option Expr
  | .fvar z => if z == x then some y else none
  | .app f a => match renameFirst x y f with
    | some f => some (.app f a)
    | none => (renameFirst x y a).map (.app f)
  | _ => none

/-- A step rule, `∀ data, premises → next from to`, with premises rewritten so that what they ask for can be found:
    a known list is taken apart for `l = a ++ b`, and for a test `p … = true` on a known list and an unknown value of
    its elements' type, the value is also looked for in the list (as a further rule, since the test may mean otherwise). -/
partial def seededRules (rule : Expr) : MetaM (Array Expr) :=
  forallTelescope rule fun xs concl => do
    let «from» := concl.appFn!.appArg!
    -- a variable that occurs twice in the state the rule starts from is renamed, and an equation added
    if let some x := repeated? «from» then
      return ← withLocalDeclD `again (← x.getType) fun y => do
        let f' := (renameFirst x y «from»).getD «from»
        let body ← mkForallFVars (← xs.filterM fun x => do isProp (← inferType x)) (mkApp2 concl.appFn!.appFn! f' concl.appArg!)
        let data ← xs.filterM fun x => return !(← isProp (← inferType x))
        seededRules (← mkForallFVars (data.push y) (← mkArrow (← mkEq y (.fvar x)) body))
    let known := (collectFVars {} «from»).fvarSet
    let isKnown (e : Expr) := (collectFVars {} e).fvarSet.all known.contains
    let data ← xs.filterM fun x => return !(← isProp (← inferType x))
    let props ← xs.filterM fun x => do isProp (← inferType x)
    let mut plain := #[]; let mut seeded := #[]
    for p in props do
      let t ← inferType p
      let mut t' := t
      if let some (_, a, b) := t.eq? then
        for (l, r) in [(a, b), (b, a)] do
          if l.isAppOfArity ``HAppend.hAppend 6 && isKnown r && !isKnown l then
            t' ← mkAppM ``Splits #[l.appFn!.appArg!, l.appArg!, r]
        if b.isConstOf ``Bool.true then
          for l in a.getAppArgs do
            for x in a.getAppArgs do
              if isKnown l && !isKnown x then
                let lt ← whnf (← inferType l)
                unless lt.isAppOfArity ``List 1 do continue
                if ← isDefEq lt.appArg! (← inferType x) then
                  seeded := seeded.push (← mkAppM ``List.Mem #[x, l])
      plain := plain.push t'
    let close (ps : Array Expr) := do mkForallFVars data (← ps.foldrM (fun p e => mkArrow p e) concl)
    if seeded.isEmpty then return #[← close plain]
    return #[← close (seeded ++ plain), ← close plain]

/-- A step rule with one of the relations that determine its next state replaced by that relation's rules, so that each
    way to take a step is a rule of its own: `Step w w' → next w w'` becomes one rule for each rule of `Step`.
    `none` if there is no such relation. Recursive relations are left alone. -/
def inlineOnce (rule : Expr) : MetaM (Option (Array Expr)) := do
  let st ← saveState
  let (ms, _, concl) ← forallMetaTelescope rule
  let props ← ms.filterMapM fun m => do
    let t ← inferType m
    return if ← isProp t then some t else none
  let before ← getMVars concl.appFn!.appArg!
  let new := (← getMVars concl.appArg!).filter (!before.contains ·)
  let mut found := none
  for p in props, k in [0:props.size] do
    if found.isSome || p.isAppOf ``Eq then continue
    if let some (.inductInfo info) := p.getAppFn.constName?.bind (← getEnv).find? then
      if !info.isRec && (← getMVars p).any new.contains then found := some (k, p, info)
  let some (k, p, info) := found | do st.restore; return none
  let mut out := #[]
  for c in info.ctors do
    let here ← saveState
    let (cs, _, t) ← forallMetaTelescope (← getConstInfo c).type
    if ← isDefEq t p then
      let inner ← cs.filterMapM fun m => do
        let t ← inferType m
        return if ← isProp t then some t else none
      let body ← instantiateMVars (← (inner ++ props.eraseIdx! k).foldrM (fun p e => mkArrow p e) concl)
      out := out.push (← mkForallFVars ((← getMVars body).map mkMVar) body)
    here.restore
  st.restore
  return some out

/-- Expanding rules can give two variables one name, and the deriver tells them apart by name. -/
partial def distinctNames (e : Expr) (used : Array Name := #[]) : Expr :=
  match e with
  | .forallE n t b bi =>
    let n := n.eraseMacroScopes
    let n := if used.contains n then n.appendIndexAfter used.size else n
    .forallE n t (distinctNames b (used.push n)) bi
  | e => e

/-- The step rules, expanded by `inlineOnce` while there are at most `limit` of them. -/
def inlineSteps (rules : Array Expr) (limit : Nat := 120) : MetaM (Array Expr) := do
  let mut done := #[]; let mut todo := rules.toList
  for _ in [0:1000] do
    match todo with
    | [] => break
    | r :: rest =>
      match ← inlineOnce r with
      | some rs =>
        if done.size + rest.length + rs.size ≤ limit then todo := rs.toList ++ rest
        else done := done.push r; todo := rest
      | none => done := done.push r; todo := rest
  return done ++ todo.toArray

/-- Whether `a` is built by the constructor that `b` is built by. -/
def sameConstructor? (a b : Expr) : MetaM (Option Expr) := do
  let some c ← isConstructorApp? b | return none
  let ty ← whnf (← inferType a)
  let some (.inductInfo info) := ty.getAppFn.constName?.bind (← getEnv).find? | return none
  unless info.numIndices == 0 && info.ctors.length > 1 do return none
  let minors ← info.ctors.toArray.mapM fun k => do
    let t ← instantiateForall (← inferType (mkConst k ty.getAppFn.constLevels!)) ty.getAppArgs
    forallTelescope t fun fields _ => mkLambdaFVars fields (toExpr (k == c.name))
  let motive := .lam `x ty (mkConst ``Bool) .default
  return some (mkAppN (mkConst (mkCasesOnName info.name) (.succ .zero :: ty.getAppFn.constLevels!)) (ty.getAppArgs ++ #[motive, a] ++ minors))

/-- The values of a type without fields, such as a set of process names; `none` for other types. -/
def allValues? (ty : Expr) : MetaM (Option (Array Expr)) := do
  let some (.inductInfo info) := (← whnf ty).constName?.bind (← getEnv).find? | return none
  unless info.ctors.length ≤ 6 && info.levelParams.isEmpty do return none
  for c in info.ctors do
    if (← getConstInfo c).type.isForall then return none
  return some (info.ctors.toArray.map (mkConst ·))

/-- `t` for some value of its variables other than `w`, if those have few values. -/
def forSome? (w : Expr) (t : Expr) : MetaM (Option Expr) := do
  let mut cases := #[t]
  for x in (collectFVars {} t).fvarIds do
    if x == w.fvarId! then continue
    let some vs ← allValues? (← x.getType) | return none
    cases := cases.flatMap fun c => vs.map fun v => c.replaceFVar (.fvar x) v
    if cases.size > 36 then return none
  return some (cases.pop.foldr mkOr cases.back!)

/-- The premises of the theorem about a value `w` with `R w`, as Boolean functions of it. Of a premise `f w = some v` with
    another unknown `v`, only that `f w` is a `some` is kept; an unknown with few values is tried at each. -/
def premisesOn (prop : Term) (R : Name) : TermElabM (Array Expr) := do
  let e ← Term.elabTerm prop (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  forallTelescopeReducing (← instantiateMVars e) fun xs _ => do
    let some h ← xs.findM? fun x => return (← inferType x).isAppOf R | return #[]
    let w := (← inferType h).appArg!
    unless w.isFVar do return #[]
    xs.filterMapM fun x => do
      let t ← inferType x
      if x == h || !(← isProp t) || !t.containsFVar w.fvarId! then return none
      if t.hasAnyFVar (· != w.fvarId!) then
        if let some t ← forSome? w t then
          try return some (← mkLambdaFVars #[w] (← mkDecide t)) catch _ => return none
        let some (_, a, b) := t.eq? | return none
        for (a, b) in [(a, b), (b, a)] do
          if a.containsFVar w.fvarId! && !a.hasAnyFVar (· != w.fvarId!) then
            if let some e ← sameConstructor? a b then return some (← mkLambdaFVars #[w] e)
        return none
      try return some (← mkLambdaFVars #[w] (← mkDecide t)) catch _ => return none

/-- The values the functions in `premises` compute from the state, as functions of it. -/
def observers (premises : Array Expr) : MetaM (Array Expr) := do
  let out ← IO.mkRef (#[] : Array Expr)
  for p in premises do
    lambdaTelescope p fun ws body => do
      let w := ws[0]!
      Meta.forEachExpr body fun e => do
        if e.isApp && e.containsFVar w.fvarId! && !e.hasAnyFVar (· != w.fvarId!) then
          let t ← inferType e
          if !(← isProp t) && !t.isConstOf ``Bool && !(← isProof e) && (← isType t) && !t.isForall && (← isClass? t).isNone then
            let f ← mkLambdaFVars #[w] e
            unless (← out.get).contains f do out.modify (·.push f)
  out.get

/-- As `deriveWalk`, walking towards what `prop` asks of a value with `R`. -/
def deriveSteeredWalk (R : Name) (prop : Term) (steps seed : Nat) : CommandElabM Unit := do
  let startName := R ++ `SteerStart
  let nextName := R ++ `SteerNext
  let some (α, starts, nexts) ← liftTermElabM (walkRules? R (mkConst startName) (mkConst nextName)) | return
  let ty ← liftTermElabM (PrettyPrinter.delab α)
  let genFor := mkIdent `_root_.BacktrackGenFor
  let gen := mkIdent `_root_.BacktrackGenFor.gen
  let P := mkIdent `P
  -- one relation for each rule, so that the walk can choose among them
  let fresh := !(← getEnv).contains startName
  let rules ← liftTermElabM do
    let rs ← inlineSteps (nexts.map (·.2))
    let rs ← rs.flatMapM (m := MetaM) seededRules
    rs.mapIdxM fun i t => do
      let n := nextName.appendIndexAfter (i + 1)
      let t := t.replace fun e => if e.isConstOf nextName then some (mkConst n) else none
      return (n, distinctNames t)
  if fresh then
    liftTermElabM do
      addRelation startName (← mkArrow α (mkSort .zero)) starts
      for (n, t) in rules do addRelation n (← mkArrow α (← mkArrow α (mkSort .zero))) #[(`mk, t)]
    quietly <| elabCommand (← `(command| derive_mutual (∃ (w : $ty), $(mkCIdent startName) w)))
  let mut draws : Array Term := #[]
  let sampler := mkIdent `_root_.Specimen.Sampler
  let ok := mkIdent `_root_.Specimen.Sampler.Res.ok
  let refute := mkIdent `_root_.Specimen.Sampler.Res.refute
  let fail := mkIdent `_root_.Specimen.Sampler.Res.fail
  let abort := mkIdent `_root_.Specimen.Sampler.Res.abort
  let run (d : Term) : CommandElabM Term := `(match ($d : $sampler $ty) g with
    | $ok:ident w g => (some w, g)
    | $refute:ident g => (none, g)
    | $fail:ident _ g => (none, g)
    | $abort:ident _ => (none, (stdNext g).2))
  for (n, _) in rules do
    let next := mkCIdent n
    if fresh then
      let saved := (← get).messages
      -- the test's weights are for building large values, which is the wrong bias for choosing within a state
      withScope (fun scope => { scope with opts := (scope.opts.erase `specimen.weightFn).erase `specimen.weightModifier }) do
        quietly <| elabCommand (← `(command| derive_mutual (fun w => ∃ (w' : $ty), $next w w')))
      modify fun st => { st with messages := saved }
    let usable ← liftTermElabM do
      let e ← Term.elabType (← `(∀ w : $ty, $genFor $ty (fun w' => $next w w')))
      forallTelescope (← instantiateMVars e) fun _ c => return (← trySynthInstance c) matches .some _
    if usable then
      let d ← run (← `($gen ($P := fun w' => $next w w') 8 8))
      draws := draws.push (← `(fun (w : $ty) (g : StdGen) => $d))
    else logInfo m!"specimen.steer: no generator for {n}"
  let start ← run (← `($gen ($P := fun w => $(mkCIdent startName) w) 8 8))
  let goals ← liftTermElabM (premisesOn prop R)
  let mut goalTerms : Array Term := #[]
  let tag := (← getEnv).constants.fold (fun n c _ => if (R ++ `steered).isPrefixOf c then n + 1 else n) 0
  for e in goals, i in [0:goals.size] do
    let n := R ++ `steered ++ .mkSimple s!"goal{tag}_{i}"
    liftTermElabM do
      addAndCompile <| .defnDecl { name := n, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe }
    goalTerms := goalTerms.push (← `(if $(mkCIdent n) w then 1 else 0))
  let parts ← (← liftTermElabM (partsOf 3 α)).mapM fun p => do p (← `(w))
  let mut watched : Array Term := #[]
  for e in (← liftTermElabM (observers goals)).extract 0 6, i in [0:6] do
    let n := R ++ `steered ++ .mkSimple s!"value{tag}_{i}"
    let .forallE _ _ t _ ← liftTermElabM (inferType e) | continue
    let ps ← liftTermElabM (partsOf 4 t)
    if ps.isEmpty then continue
    let ok ← try
        liftTermElabM do
          addAndCompile <| .defnDecl { name := n, levelParams := [], type := ← inferType e, value := e, hints := .abbrev, safety := .safe }
        pure true
      catch _ => pure false
    if ok then
      let o := mkIdent `o
      let vs ← ps.mapM fun p => p o
      watched := watched.push (← `(let $o := $(mkCIdent n) w; #[$vs,*]))
  let pool := mkIdent (rootNamespace ++ R ++ `steered ++ .mkSimple s!"states{tag}")
  let choose := mkIdent `_root_.chooseNat
  let genField := mkIdent `gen
  elabCommand (← `(command|
    def $pool : Array $ty := steeredWalk (fun g => $start) #[$draws,*] (fun w => #[$parts,*] ++ #[$watched,*].flatten ++ #[$goalTerms,*])
      $(quote goals.size) reprStr $(quote steps) $(quote seed)))
  elabCommand (← `(command|
    instance : $genFor $ty (fun w => $(mkCIdent R) w) where
      $genField:ident _ _ := do
        let i ← $choose:ident 0 ($(pool).size - 1) (Nat.zero_le _)
        match ($pool : Array $ty)[i]? with
        | some w => pure w
        | none => default))

end Specimen.Tactic
