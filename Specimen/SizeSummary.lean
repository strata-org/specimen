import Lean

/-!
# Size summaries

A size summary of a relation `R` bounds one argument's `sizeOf` by others':
`R a₀ … aₙ → sizeOf aⱼ ≤ Σ_{i ∈ S} sizeOf aᵢ + c`. It lets a recursive call on a search's output
terminate (`SortsTo axs axs'`, then a call on `axs'`).

The facts are inferred Houdini-style (Flanagan–Leino): every candidate is assumed, and those some
constructor does not preserve are weakened or dropped, to a fixpoint. Constructors are read
through their `sizeOf_spec`, functions through bounds tagged `@[specimen_size]`. Each fact used is
proved as a lemma `R.specimen_size_j_S`, by structural recursion on the derivation and `omega`.
-/

open Lean Meta Elab Command

namespace Specimen.SizeSummary

/-- Tags a bound `sizeOf (f x₁ … xₖ) ≤ sizeOf xᵢ + … + c`, used for relations that apply `f`. -/
initialize sizeAttr : TagAttribute ←
  registerTagAttribute `specimen_size
    "a bound `sizeOf (f x …) ≤ sizeOf x + … + c` on a function's result, for Specimen's size summaries"

/-- `sizeOf aⱼ ≤ Σ_{i ∈ ins} sizeOf aᵢ + c`, over a relation's arguments (its parameters too). -/
structure Fact where
  out : Nat
  ins : List Nat
  c : Int
  deriving BEq, Repr, Inhabited

/-- The lemma of `rel`'s fact `f` derived in module `mod`. The module is part of the name so that
    unrelated modules deriving for the same relation can both be imported. -/
def Fact.lemmaName (rel : Name) (f : Fact) (mod : Name) : Name :=
  let site := (toString mod).map fun c => if c == '.' then '_' else c
  rel ++ Name.mkSimple s!"specimen_size_{f.out}_{"_".intercalate (f.ins.map toString)}__{site}"

/-- A linear form whose atoms stand for the `sizeOf` of a term, or for a natural under `natAtom`. -/
structure Lin where
  coeffs : List (Expr × Int) := []
  const : Int := 0
  deriving Inhabited

def Lin.coeff (l : Lin) (a : Expr) : Int := ((l.coeffs.find? (·.1 == a)).map (·.2)).getD 0

def Lin.add (l m : Lin) : Lin := Id.run do
  let mut cs := l.coeffs
  for (a, k) in m.coeffs do
    if cs.any (·.1 == a) then cs := cs.map fun (b, j) => if b == a then (b, j + k) else (b, j)
    else cs := cs ++ [(a, k)]
  return { coeffs := cs.filter (·.2 != 0), const := l.const + m.const }

def Lin.scale (k : Int) (l : Lin) : Lin :=
  { coeffs := l.coeffs.map fun (a, j) => (a, k * j), const := k * l.const }

def Lin.atom (a : Expr) : Lin := { coeffs := [(a, 1)] }
def Lin.num (n : Int) : Lin := { const := n }

/-- The sides of `a ≤ b`. -/
def leSides? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 then some (e.appFn!.appArg!, e.appArg!) else none

/-- Marks an opaque natural number as an atom. -/
def natAtom (e : Expr) : Expr := mkApp (mkConst `Specimen.SizeSummary.natAtom) e

/-- A user bound used by a check: the lemma and its instantiated arguments. -/
abbrev Use := Name × Array Expr

/-- The `[specimen_size]` lemmas, by the function their left side applies. -/
def userLemmas (f : Name) : MetaM (List Name) := do
  let env ← getEnv
  let mut names : Array Name := (sizeAttr.ext.getState env).toList.toArray
  for i in [:env.header.moduleNames.size] do
    names := names ++ sizeAttr.ext.getModuleEntries env i
  let mut out := []
  for n in names do
    let some ci := env.find? n | continue
    let head ← forallTelescopeReducing ci.type fun _ ty => do
      match leSides? ty with
      | some (lhs, _) =>
        if lhs.isAppOfArity ``SizeOf.sizeOf 3 then pure lhs.appArg!.getAppFn.constName? else pure none
      | none => pure none
    if head == some f then out := n :: out
  return out

mutual
/-- A right side of `sizeOf_spec` or of a user's bound, as a linear form. -/
partial def linOfNat (upper : Bool) (uses : IO.Ref (List Use)) (e : Expr) : MetaM Lin := do
  let e := e.consumeMData
  if let some n := e.nat? then return .num n
  if let some n := e.rawNatLit? then return .num n
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return (← linOfNat upper uses e.appFn!.appArg!).add (← linOfNat upper uses e.appArg!)
  if e.isAppOfArity ``SizeOf.sizeOf 3 then return ← linOf upper uses e.appArg!
  return .atom (natAtom e)

/-- `sizeOf e` as a linear form: exact by the constructors' `sizeOf_spec`, or with `upper` an upper
    bound that may also use the user's bounds. -/
partial def linOf (upper : Bool) (uses : IO.Ref (List Use)) (e : Expr) : MetaM Lin := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``id 2 then return ← linOf upper uses e.appArg!
  if (← whnfR (← inferType e)).isConstOf ``Nat then
    if let some n := e.nat? then return .num n
    if let some n := e.rawNatLit? then return .num n
  let some c := e.getAppFn.constName? | return .atom e
  let env ← getEnv
  let rhs? : Option Expr ← do
    if env.isConstructor c && env.contains (c ++ `sizeOf_spec) then
      try
        let thm ← mkConstWithFreshMVarLevels (c ++ `sizeOf_spec)
        let (_, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
        let some (_, lhs, rhs) := ty.eq? | pure none
        if lhs.isAppOfArity ``SizeOf.sizeOf 3 && (← isDefEq lhs.appArg! e) then
          pure (some (← instantiateMVars rhs))
        else pure none
      catch _ => pure none
    else pure none
  if let some rhs := rhs? then return ← linOfNat upper uses rhs
  if upper then
    for lem in ← userLemmas c do
      try
        let thm ← mkConstWithFreshMVarLevels lem
        let (mvs, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
        let some (lhs, rhs) := leSides? ty | continue
        if lhs.isAppOfArity ``SizeOf.sizeOf 3 && (← isDefEq lhs.appArg! e) then
          let rhs ← instantiateMVars rhs
          uses.modify ((lem, ← mvs.mapM instantiateMVars) :: ·)
          return ← linOfNat upper uses rhs
      catch _ => pure ()
  return .atom e
end

/-- How far `l` exceeds `r`: by atom and by constant. -/
def excess (l r : Lin) : Int :=
  max 0 (l.const - r.const) + l.coeffs.foldl (fun acc (a, k) => acc + max 0 (k - r.coeff a)) 0

/-- `l ≤ r` for every value of the atoms, given upper bounds `ub` on some. Compares coefficients
    after replacing atoms of `l` in excess by their bounds, trying the two best replacements at each
    step, to depth `fuel`. -/
partial def leq (ub : List (Expr × Lin)) (l r : Lin) (fuel : Nat := 6) : Bool :=
  excess l r == 0 || match fuel with
    | 0 => false
    | fuel + 1 =>
      let steps := l.coeffs.flatMap fun (a, k) =>
        if k > r.coeff a && k > 0 then
          (ub.filter (·.1 == a)).map fun (_, bl) => (l.add (Lin.scale (-k) (.atom a))).add (Lin.scale k bl)
        else []
      let best := (steps.toArray.qsort fun x y => excess x r < excess y r).toList.take 2
      best.any fun l' => leq ub l' r fuel

/-- A relation's arguments that are values, not types, instances or proofs. -/
def valueArgs (rel : Name) : MetaM (List Nat) := do
  let some (.inductInfo ii) := (← getEnv).find? rel | return []
  forallTelescopeReducing ii.type fun xs _ => do
    let mut out := []
    for h : i in [:xs.size] do
      let ty ← inferType xs[i]
      if !(← isProp ty) && !(← whnfR ty).isSort && (← isClass? ty).isNone then out := out ++ [i]
    return out

/-- `summaries`' answers, by relation. -/
initialize cache : IO.Ref (Std.HashMap Name (List Fact)) ← IO.mkRef {}

/-- Whether constructor `ctor` preserves `f`, given `facts` for its premises' relations. Returns the
    user bounds used. -/
def checkCtor (facts : Name → List Fact) (ctor : Name) (f : Fact) :
    MetaM (Option (List Use)) := do
  let ci ← getConstInfoCtor ctor
  forallTelescopeReducing ci.type fun xs concl => do
    let uses ← IO.mkRef []
    let args := concl.getAppArgs
    -- bounds on the premises' arguments, by their relations' facts
    let mut ub : List (Expr × Lin) := []
    for x in xs do
      let ty ← whnfR (← inferType x)
      let some r := ty.getAppFn.constName? | continue
      unless (← isInductive r) && (← isProp ty) do continue
      let rargs := ty.getAppArgs
      for g in facts r do
        let some o := rargs[g.out]? | continue
        let o := o.consumeMData
        let o := if o.isAppOfArity ``id 2 then o.appArg! else o
        unless o.isFVar do continue
        let mut b : Lin := .num g.c
        for i in g.ins do
          let some a := rargs[i]? | continue
          b := b.add (← linOf true uses a)
        ub := ub ++ [(o, b)]
    let some lhs := args[f.out]? | return none
    let l ← linOf true uses lhs
    let mut r : Lin := .num f.c
    for i in f.ins do
      let some a := args[i]? | return none
      r := r.add (← linOf false uses a)
    if leq ub l r then return some (← uses.get) else return none

/-- The relations, other than `rel`, of the premises of `rel`'s constructors. -/
private def premiseRels (rel : Name) (ctors : List Name) : MetaM (List Name) := do
  let mut out := []
  for c in ctors do
    let ci ← getConstInfoCtor c
    let rs ← forallTelescopeReducing ci.type fun xs _ => xs.toList.filterMapM fun x => do
      let ty ← whnfR (← inferType x)
      let some r := ty.getAppFn.constName? | return none
      if r != rel && (← isInductive r) && (← isProp ty) then return some r else return none
    for r in rs do
      unless out.contains r do out := out ++ [r]
  return out

/-- The initial candidates: each value argument bounded by each other one, and by all the others
    together, at the lowest constant. -/
private def candidates (vals : List Nat) : List Fact :=
  vals.flatMap fun j =>
    let rest := vals.filter (· != j)
    let sets := rest.map ([·]) ++ (if rest.length ≥ 2 then [rest] else [])
    sets.map fun s => { out := j, ins := s, c := -2 }

/-- The size facts of `rel`: candidates weakened or dropped until every constructor preserves them.
    A relation in a mutual block has none. -/
partial def summaries (rel : Name) (visiting : List Name := []) : MetaM (List Fact) := do
  if let some fs := (← cache.get)[rel]? then return fs
  if visiting.contains rel then return []
  -- a relation defined by a definition (`LT.lt`) has no constructors to read
  let some (.inductInfo ii) := (← getEnv).find? rel | return []
  if ii.all.length > 1 then return []
  let vals ← valueArgs rel
  let mut others : Std.HashMap Name (List Fact) := {}
  for r in ← premiseRels rel ii.ctors do
    others := others.insert r (← summaries r (rel :: visiting))
  let mut cands := candidates vals
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < 64 do
    changed := false
    rounds := rounds + 1
    let cur := cands
    let facts (r : Name) : List Fact := if r == rel then cur else others.getD r []
    let mut next : List Fact := []
    for f in cur do
      let ok ← ii.ctors.allM fun c => return (← checkCtor facts c f).isSome
      if ok then next := next ++ [f]
      else
        changed := true
        if f.c < 2 then next := next ++ [{ f with c := f.c + 1 }]
    cands := next
  -- a bound by all the others only when no single one bounds
  let fs := cands.filter fun f => f.ins.length == 1 ||
    !cands.any fun g => g.out == f.out && g.ins.length == 1
  cache.modify (·.insert rel fs)
  return fs

/-! ## The lemmas -/

/-- Each relation's facts with proved lemmas, and the lemmas. -/
initialize proved : IO.Ref (Std.HashMap Name (List (Fact × Name))) ← IO.mkRef {}

/-- The constructors a term applies, for their `sizeOf_spec`. -/
def ctorsIn (e : Expr) : MetaM (List Name) := do
  let env ← getEnv
  return e.foldConsts [] fun c acc => if env.isConstructor c && !acc.contains c then c :: acc else acc

/-- Rename a telescope's variables so that terms over them delaborate to the emitted binders. -/
def withNames {α} (xs : Array Expr) (names : Array Name) (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  for (x, n) in xs.zip names do lctx := lctx.setUserName x.fvarId! n
  withLCtx lctx (← getLocalInstances) k

/-- The binders and statement of the lemma of `rel`'s fact `f`; `ty` is `rel`'s type. -/
private def lemmaSignature (rel : Name) (ty : Expr) (f : Fact) :
    MetaM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder) × Term) :=
  forallTelescopeReducing ty fun xs _ => do
    let names := (List.range xs.size).toArray.map fun i => Name.mkSimple s!"a{i}"
    withNames xs names do
      let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      for (x, n) in xs.zip names do
        let ty ← PrettyPrinter.delab (← inferType x)
        if (← isClass? (← inferType x)).isSome then
          bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| [$(mkIdent n) : $ty]))
        else bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| {$(mkIdent n) : $ty}))
      let call ← `(@$(mkIdent rel) $(names.map (mkIdent ·))*)
      bs := bs.push (← `(Lean.Parser.Term.bracketedBinderF| (h : $call)))
      let sz (i : Nat) : MetaM Term := `(sizeOf $(mkIdent names[i]!))
      let rhs : Term ← match f.ins with
        | [] => `(0)
        | i :: is => is.foldlM (fun acc j => do `($acc + $(← sz j))) (← sz i)
      let lhs ← sz f.out
      let stmt ← if f.c ≥ 0 then
          `($lhs ≤ $rhs + $(Syntax.mkNumLit (toString f.c)))
        else `($lhs + $(Syntax.mkNumLit (toString (-f.c))) ≤ $rhs)
      return (bs, stmt)

/-- The `sizeOf_spec` lemmas of the constructors in `es`. -/
private def specLemmas (es : List Expr) : MetaM (List Name) := do
  let env ← getEnv
  let mut specs := []
  for e in es do
    for k in ← ctorsIn e do
      if env.contains (k ++ `sizeOf_spec) && !specs.contains (k ++ `sizeOf_spec) then
        specs := specs ++ [k ++ `sizeOf_spec]
  return specs

/-- `have`s of the user bounds that `linOf` uses on a constructor's conclusion and premises. -/
private def userBoundHaves (concl : Expr) (xs : Array Expr) : MetaM (Array (TSyntax `tactic)) := do
  let uses ← IO.mkRef ([] : List Use)
  for a in concl.getAppArgs do
    discard <| linOf true uses a
  for x in xs do
    let ty ← whnfR (← inferType x)
    if ← isProp ty then
      for a in ty.getAppArgs do discard <| linOf true uses a
  (← uses.get).eraseDups.toArray.mapM fun (lem, as) => do
    let explicit ← forallTelescopeReducing (← getConstInfo lem).type fun ys _ => ys.mapM fun y => do
      return (← y.fvarId!.getBinderInfo).isExplicit
    let targs ← (as.zip explicit).mapM fun (a, ex) =>
      (if ex then PrettyPrinter.delab a else `(_) : MetaM Term)
    `(tactic| have := @$(mkIdent lem) $targs*)

/-- The match alternative for constructor `c`: `have` its premises' facts (from `factsOf`) and the
    user bounds it uses, then `simp only [sizeOf_spec …]` and `omega`. -/
private def ctorAlt (factsOf : Name → MetaM (List (Fact × Name))) (c : Name) :
    MetaM (TSyntax ``Lean.Parser.Term.matchAlt) := do
  let ci ← getConstInfoCtor c
  forallTelescopeReducing ci.type fun xs concl => do
    let names := (List.range xs.size).toArray.map fun i =>
      if i < ci.numParams then Name.mkSimple s!"a{i}" else Name.mkSimple s!"x{i}"
    withNames xs names do
      let mut tacs : Array (TSyntax `tactic) := #[]
      for h : i in [:xs.size] do
        let ty ← whnfR (← inferType xs[i])
        let some r := ty.getAppFn.constName? | continue
        unless (← isInductive r) && (← isProp ty) do continue
        for (_, lem) in ← factsOf r do
          tacs := tacs.push (← `(tactic| have := $(mkIdent lem) $(mkIdent names[i]!)))
      let specs ← specLemmas (concl.getAppArgs.toList ++ (← xs.toList.mapM inferType))
      tacs := tacs ++ (← userBoundHaves concl xs)
      let specIds := (specs ++ [``sizeOf_nat]).toArray.map mkIdent
      tacs := tacs.push (← `(tactic| (try simp only [$[$specIds:ident],*] at *)))
      tacs := tacs.push (← `(tactic| omega))
      let pats ← (List.range xs.size).toArray.mapM fun i =>
        if i < ci.numParams then `(_) else `($(mkIdent names[i]!):ident)
      let seq ← `(tactic| ($[$tacs]*))
      `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent c) $pats* => by $seq:tactic)

/-- The lemmas of `rel`'s facts `fs`, by structural recursion on the derivation. The lemmas of its
    premises' relations must be proved already. -/
def lemmaCmds (rel : Name) (fs : List Fact) : MetaM (Array (TSyntax `command)) := do
  let mod ← getMainModule
  let ii ← getConstInfoInduct rel
  let recursive ← ii.ctors.anyM fun c => do
    let ci ← getConstInfoCtor c
    forallTelescopeReducing ci.type fun xs _ => xs.anyM fun x => do
      return (← whnfR (← inferType x)).getAppFn.constName? == some rel
  let factsOf (r : Name) : MetaM (List (Fact × Name)) := do
    if r == rel then return fs.map fun f => (f, f.lemmaName rel mod)
    return ((← proved.get)[r]?).getD []
  let alts ← ii.ctors.toArray.mapM (ctorAlt factsOf)
  let body ← `(match h with $alts:matchAlt*)
  let cmds ← fs.toArray.mapM fun f => do
    let (bs, stmt) ← lemmaSignature rel ii.type f
    let name := mkIdent (`_root_ ++ f.lemmaName rel mod)
    if recursive then
      `(command| theorem $name:ident $bs* : $stmt := $body termination_by structural h)
    else `(command| theorem $name:ident $bs* : $stmt := $body)
  if recursive && cmds.size > 1 then return #[← `(command| mutual $cmds* end)] else return cmds

/-- Elaborate the lemmas of `rel`'s facts `fs` in a transaction, rolled back unless all are
    accepted. -/
private def tryLemmas (rel : Name) (fs : List Fact) : CommandElabM Bool := do
  let mod ← getMainModule
  let saved ← get
  let errors (s : Command.State) := (s.messages.toList.filter (·.severity == .error)).length
  let cmds ← liftTermElabM (lemmaCmds rel fs)
  let opts (o : Options) : Options := (o.setBool `Elab.async false).setBool `linter.unusedSimpArgs false
  withScope (fun sc => { sc with opts := opts sc.opts }) do
    for c in cmds do
      try elabCommand c catch e => logError e.toMessageData
  let env ← getEnv
  if errors (← get) == errors saved && fs.all fun f => env.contains (f.lemmaName rel mod) then
    return true
  set saved
  return false

/-- Prove the lemmas of `rel`'s facts, after those of its premises' relations. A rejected block is
    retried fact by fact, and facts that still fail are dropped. Returns the proved facts. -/
partial def proveFacts (rel : Name) (visiting : List Name := []) : CommandElabM (List (Fact × Name)) := do
  let mod ← getMainModule
  if let some ps := (← proved.get)[rel]? then return ps
  if visiting.contains rel then return []
  let fs ← liftTermElabM (summaries rel)
  if fs.isEmpty then
    proved.modify (·.insert rel [])
    return []
  let ii ← getConstInfoInduct rel
  for r in ← liftTermElabM (premiseRels rel ii.ctors) do
    discard <| proveFacts r (rel :: visiting)
  let env ← getEnv
  -- proved in an earlier module
  if fs.all fun f => env.contains (f.lemmaName rel mod) then
    let ps := fs.map fun f => (f, f.lemmaName rel mod)
    proved.modify (·.insert rel ps)
    return ps
  let mut ok : List Fact := []
  if ← tryLemmas rel fs then ok := fs
  else
    for f in fs do
      if ← tryLemmas rel [f] then ok := ok ++ [f]
  let ps := ok.map fun f => (f, f.lemmaName rel mod)
  proved.modify (·.insert rel ps)
  return ps

end Specimen.SizeSummary
