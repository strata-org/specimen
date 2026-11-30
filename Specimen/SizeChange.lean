import Specimen.Schedules
import Specimen.SizeSummary

/-!
# Size-change termination

Termination of a block of total workers (`Specimen.DeriveTotal`) by Agda's size-change criterion
(Abel–Altenkirch call matrices with Ben-Amram's weights): close the calls between members under
composition, and require every idempotent self-call to decrease some input on its diagonal. Lean
still needs a measure, so certificates are read off the calls, cheapest first: a structurally
decreasing input, a decreasing `sizeOf`, a scaled `sizeOf` with ranks, a sum of `sizeOf`s, a
lexicographic tuple. Lean checks whichever is used, so the analysis need not be exact.
-/

open Lean Schedules

namespace Specimen.SizeChange

/-- What a call knows about one argument relative to one input. A weight `k` bounds the argument
    by the input less `k` constructors (`k < 0`: grown by at most `-k`). -/
structure Entry where
  weight : Int
  /-- The argument is the input itself. -/
  ident : Bool
  deriving BEq, Repr, Inhabited

/-- The stronger of two facts about one argument. -/
def Entry.best (a b : Entry) : Entry :=
  if a.weight > b.weight then a else if b.weight > a.weight then b else { a with ident := a.ident || b.ident }

/-- A call from member `caller` to member `callee`. `m[i][j]` relates the caller's input `i` to
    the callee's argument `j`; `none` means nothing is known. -/
structure Call where
  caller : Nat
  callee : Nat
  m : Array (Array (Option Entry))
  deriving BEq, Repr, Inhabited

/-- Clamp a weight to `[-depth, depth]`, so that there are finitely many matrices. -/
def cap (depth : Nat) (w : Int) : Int := max (-(depth : Int)) (min depth w)

/-- `a` followed by `b`: weights add along a path, and the strongest path wins. -/
def Call.comp (depth : Nat) (a b : Call) : Call := Id.run do
  let rows := a.m.size
  let cols := (b.m[0]?.map (·.size)).getD 0
  let mut m : Array (Array (Option Entry)) := Array.replicate rows (Array.replicate cols none)
  for i in [:rows] do
    for k in [:cols] do
      let mut e : Option Entry := none
      for j in [:b.m.size] do
        match a.m[i]![j]?.join, b.m[j]![k]?.join with
        | some x, some y =>
          let z : Entry := { weight := cap depth (x.weight + y.weight), ident := x.ident && y.ident }
          e := some (match e with | some e' => e'.best z | none => z)
        | _, _ => pure ()
      m := m.set! i (m[i]!.set! k e)
  return { caller := a.caller, callee := b.callee, m }

/-- The calls closed under composition, or `none` past `limit` of them. -/
def closure (depth : Nat) (calls : List Call) (limit : Nat := 4000) : Option (List Call) := Id.run do
  let mut all := calls.eraseDups
  let mut frontier := all
  while !frontier.isEmpty do
    let mut next : List Call := []
    for a in all do
      for b in frontier do
        for (x, y) in [(a, b), (b, a)] do
          if x.callee == y.caller then
            let c := x.comp depth y
            unless all.contains c || next.contains c do next := c :: next
    all := all ++ next
    frontier := next
    if all.length > limit then return none
  return some all

/-- Agda's criterion: every idempotent loop decreases some input on its diagonal. `none` if the
    closure grows past its limit. -/
def terminates (depth : Nat) (calls : List Call) : Option Bool := do
  let cl ← closure depth calls
  return cl.all fun c =>
    c.caller != c.callee || c.comp depth c != c ||
      (List.range c.m.size).any fun i => match c.m[i]![i]?.join with
        | some e => e.weight ≥ 1
        | none => false

/-- `c.m[i][j]`, `none` out of range. -/
def entry (c : Call) (i j : Nat) : Option Entry := (c.m[i]?.bind (·[j]?)).join

/-- How a block's workers terminate, as Lean is told. -/
inductive Cert where
  /-- No member calls a member. -/
  | none
  /-- An input of each member, decreasing structurally. -/
  | structural (inputs : Array Nat)
  /-- An input of each member, its `sizeOf` decreasing. -/
  | single (inputs : Array Nat)
  /-- Inputs of each member, the sum of their `sizeOf`s decreasing. -/
  | sum (inputs : Array (List Nat))
  /-- Inputs of each member (`none`: the constant `0`), lexicographically. -/
  | lex (inputs : Array (List (Option Nat)))
  /-- An input of each member, measured by `scale * sizeOf x + rank`: no call grows the input, and
      one that does not shrink it goes to a member of lower rank. -/
  | scaled (inputs : Array Nat) (ranks : Array Nat) (scale : Nat)
  deriving Inhabited, Repr

/-- Each member's candidate inputs, pruned to arc consistency: an input stays only if every call
    from (to) the member has a candidate of the callee (caller) that `ok` relates it to. -/
def consistent (arity : Array Nat) (calls : List Call) (ok : Call → Nat → Nat → Bool) :
    Array (List Nat) := Id.run do
  let mut cands : Array (List Nat) := arity.map List.range
  let mut changed := true
  while changed do
    changed := false
    for c in calls do
      if c.caller == c.callee then
        let keep := cands[c.caller]!.filter fun p => ok c p p
        if keep.length != cands[c.caller]!.length then
          cands := cands.set! c.caller keep
          changed := true
      else
        let keepF := cands[c.caller]!.filter fun p => cands[c.callee]!.any (ok c p ·)
        if keepF.length != cands[c.caller]!.length then
          cands := cands.set! c.caller keepF
          changed := true
        let keepG := cands[c.callee]!.filter fun q => cands[c.caller]!.any (ok c · q)
        if keepG.length != cands[c.callee]!.length then
          cands := cands.set! c.callee keepG
          changed := true
  return cands

/-- Every choice of one element per member, the first `limit` of them. -/
private def assignments {α} (choices : Array (List α)) (limit : Nat) : List (Array α) :=
  choices.foldl (fun partials cs => (partials.flatMap fun acc => cs.map acc.push).take limit) [#[]]

/-- Inputs, one per member, whose `sizeOf` decreases on every call: at most `limit` of them. -/
def singles (arity : Array Nat) (calls : List Call) (limit : Nat := 16) : List (Array Nat) :=
  let ok (c : Call) (p q : Nat) : Bool := match entry c p q with
    | some e => e.weight ≥ 1
    | none => false
  let cands := consistent arity calls ok
  ((assignments cands 256).filter fun asg => calls.all fun c => ok c asg[c.caller]! asg[c.callee]!).take limit

/-- Each of `n` members' rank: the longest path of `flat` calls from it, or `none` if they form a
    cycle. -/
private def flatRanks (n : Nat) (flat : List Call) : Option (Array Nat) := Id.run do
  let mut rank : Array Nat := Array.replicate n 0
  let mut stable := false
  let mut rounds := 0
  while !stable && rounds ≤ n do
    stable := true
    rounds := rounds + 1
    for c in flat do
      if rank[c.caller]! < rank[c.callee]! + 1 then
        rank := rank.set! c.caller (rank[c.callee]! + 1)
        stable := false
  return if stable then some rank else none

/-- Certificates for `Cert.scaled`: an input of each member that no call grows, with ranks that drop
    along the calls that do not shrink it (a search's output bounded by a size summary, say). The
    scale exceeds every rank, so a call that shrinks its input decreases the measure regardless. -/
def scaledCerts (arity : Array Nat) (calls : List Call) (limit : Nat := 8) :
    List (Array Nat × Array Nat × Nat) := Id.run do
  let wt (c : Call) (p q : Nat) : Option Int :=
    (entry c p q).bind fun e => if e.weight ≥ 0 then some e.weight else none
  let cands := consistent arity calls fun c p q => match wt c p q with
    | some w => c.caller != c.callee || w ≥ 1
    | none => false
  let mut out := []
  for asg in assignments cands 256 do
    unless calls.all fun c => (wt c asg[c.caller]! asg[c.callee]!).isSome do continue
    let flat := calls.filter fun c => wt c asg[c.caller]! asg[c.callee]! == some 0
    if flat.isEmpty then continue
    let some rank := flatRanks arity.size flat | continue
    out := out ++ [(asg, rank, rank.foldl max 0 + 1)]
    if out.length ≥ limit then break
  return out

/-- Inputs of each member whose `sizeOf`s sum decreases on every call. Starts from all inputs, drops
    those some call does not bound by an input of the caller, then checks that every call maps the
    rest injectively into the caller's, none growing and one shrinking. -/
def sumCert (arity : Array Nat) (calls : List Call) : Option (Array (List Nat)) := Id.run do
  let mut S : Array (List Nat) := arity.map List.range
  let mut changed := true
  while changed do
    changed := false
    for c in calls do
      for q in S[c.callee]! do
        let bounded := S[c.caller]!.any fun p => match entry c p q with
          | some e => e.weight ≥ 0
          | none => false
        unless bounded do
          S := S.set! c.callee (S[c.callee]!.erase q)
          changed := true
  if S.any (·.isEmpty) then return none
  for c in calls do
    let mut used : List Nat := []
    let mut strict := false
    for q in S[c.callee]! do
      let cands := (S[c.caller]!.filter fun p => !used.contains p).filterMap fun p =>
        (entry c p q).bind fun e => if e.weight ≥ 0 then some (p, e.weight) else none
      match cands.foldl (fun (acc : Option (Nat × Int)) x => match acc with
          | some a => if x.2 > a.2 then some x else some a
          | none => some x) none with
      | some (p, w) =>
        used := p :: used
        if w ≥ 1 then strict := true
      | none => return none
    -- an unmatched input of the caller also makes the sum decrease
    unless strict || S[c.caller]!.any (fun p => !used.contains p) do return none
  return some S

/-- A lexicographic certificate of at most `maxLen` components, found before elaboration rather
    than by `GuessLex`: at each component every pending call is equal or decreasing, and some
    decrease. -/
partial def lexCert (arity : Array Nat) (calls : List Call) (maxLen : Nat := 3) :
    Option (Array (List (Option Nat))) :=
  go calls (arity.map fun _ => []) maxLen
where
  go (pending : List Call) (acc : Array (List (Option Nat))) (left : Nat) :
      Option (Array (List (Option Nat))) := Id.run do
    if pending.isEmpty then return some acc
    if left == 0 then return none
    -- each member's component: an input, or the constant `0`
    let choices : Array (List (Option Nat)) := arity.map fun n => (List.range n).map some ++ [none]
    for asg in assignments choices 512 do
      -- `some true`: decreasing, `some false`: equal, `none`: neither
      let rel (c : Call) : Option Bool :=
        match asg[c.caller]!, asg[c.callee]! with
        | none, none => some false
        | some p, some q => match entry c p q with
          | some e => if e.weight ≥ 1 then some true else if e.ident then some false else none
          | none => none
        | _, _ => none
      if pending.all (rel · |>.isSome) then
        let rest := pending.filter (rel · == some false)
        if rest.length < pending.length then
          if let some r := go rest (acc.mapIdx fun f l => l ++ [asg[f]!]) (left - 1) then
            return some r
    return none

/-! ## Calls, read off schedules -/

/-- The variables a pattern binds, each with its depth in constructors. -/
partial def patDepths (env : Environment) : Pattern → Nat → List (Name × Nat)
  | .UnknownPattern u, d => if env.isConstructor u then [] else [(u, d)]
  | .CtorPattern _ args, d => args.flatMap (patDepths env · (d + 1))
  | .LitPattern _, _ => []

/-- The caller's inputs an argument is built from: for each, how many constructors below it the
    argument is (`y :: rest` is one below `x :: y :: rest`), and whether it is that input. -/
partial def argOrigin (orig : Std.HashMap Name (List (Nat × Int × Bool))) (types : List Name) :
    ConstructorExpr → List (Nat × Int × Bool)
  | .Unknown v => (orig[v]?.getD []).map fun (i, d, exact) => (i, d, exact && d == 0)
  -- `id e` (written in a rule to fix a mode) is `e`
  | .FuncApp ``id args => match args.getLast? with
    | some a => argOrigin orig types a
    | none => []
  | .Ctor _ args =>
    -- type arguments are not parts of the value
    let os := (args.filter fun a => (varsInConstructorExpr a).any (!types.contains ·)).map
      (argOrigin orig types)
    match os with
    | [] => []
    | o :: _ =>
      -- inputs every part comes from, at the shallowest part's depth, less this constructor
      (o.map (·.1)).eraseDups.filterMap fun i =>
        let ds := os.map fun l => (l.filter (·.1 == i)).map (·.2.1)
        if ds.any (·.isEmpty) then none
        else some (i, (ds.map fun d => d.foldl max (d.head!)).foldl min (ds.head!.head!) - 1, false)
  | _ => []

/-- `e` with matched variables replaced by their patterns and the rest by their representatives
    under the rule's equations. -/
partial def expandCE (shape : Std.HashMap Name ConstructorExpr) (rep : Std.HashMap Name Name)
    (fuel : Nat) : ConstructorExpr → ConstructorExpr
  | .Unknown v =>
    match fuel, shape[v]? with
    | fuel + 1, some e => expandCE shape rep fuel e
    | _, _ => .Unknown ((rep[v]?).getD v)
  | .Ctor c args =>
    -- patterns omit a constructor's type arguments
    .Ctor c ((args.filter fun | .TyCtor .. | .Hole | .CSort _ => false | _ => true).map
      (expandCE shape rep fuel))
  | .TyCtor c args => .TyCtor c (args.map (expandCE shape rep fuel))
  | .FuncApp ``id args => match args.getLast? with
    | some a => expandCE shape rep fuel a
    | none => .FuncApp ``id []
  | .FuncApp f args => .FuncApp f (args.map (expandCE shape rep fuel))
  | e => e

/-- A rule's calls: the callee, and for each argument its origins as `argOrigin` gives them. -/
def ruleCalls (env : Environment) (inputs types : List Name) (steps : List ScheduleStep)
    (sums : Name → List SizeSummary.Fact := fun _ => []) :
    List (Name × List (List (Nat × Int × Bool))) := Id.run do
  -- each variable's origins: input, depth below it, and whether it is a part of it
  let mut orig : Std.HashMap Name (List (Nat × Int × Bool)) := {}
  for (x, i) in inputs.zipIdx do orig := orig.insert x [(i, 0, true)]
  let mut shape : Std.HashMap Name ConstructorExpr := {}
  let mut rep : Std.HashMap Name Name := {}
  let mut calls := []
  for step in steps do
    match step with
    | .Match _ s p =>
      shape := shape.insert s (constructorExprOfPattern p)
      for (i, d, exact) in orig[s]?.getD [] do
        for (v, k) in patDepths env p 0 do
          orig := orig.insert v ((orig[v]?.getD []) ++ [(i, d + k, exact)])
    -- a search's output, bounded by an argument through a size summary
    | .SuchThat vs (.NonRec (r, args)) _ =>
      for f in sums r do
        let [i] := f.ins | continue
        let some (.Unknown v) := args[f.out]? | continue
        unless vs.any (·.1 == v) do continue
        let some a := args[i]? | continue
        for (i0, w, _) in argOrigin orig types a do
          orig := orig.insert v ((orig[v]?.getD []) ++ [(i0, w - f.c, false)])
    -- an equation between variables: each has the other's origins
    | .Check (.NonRec (``Eq, args)) true =>
      match args.reverse with
      | .Unknown v :: .Unknown u :: _ =>
        let ou := orig[u]?.getD []
        let ov := orig[v]?.getD []
        orig := (orig.insert u (ou ++ ov)).insert v (ov ++ ou)
        let r := (rep[u]?).getD u
        rep := (rep.insert v r).insert u r
        rep := rep.fold (init := rep) fun acc k r' => if r' == v then acc.insert k r else acc
      | _ => pure ()
    | .Check (.Rec f args) _ | .Check (.MutRec f args) _
    | .SuchThat _ (.Rec f args) _ | .SuchThat _ (.MutRec f args) _ =>
      -- an argument that rebuilds an input is that input
      let same (a : ConstructorExpr) (i : Nat) : Bool :=
        expandCE shape rep 32 a == expandCE shape rep 32 (.Unknown inputs[i]!)
      calls := calls ++ [(f, args.map fun a =>
        let os := argOrigin orig types a
        let eq := (List.range inputs.length).filter (same a)
        os.filter (fun (i, _, _) => !eq.contains i) ++ eq.map fun i => (i, (0 : Int), true))]
    | _ => pure ()
  return calls

/-- A mode's calls to itself as call matrices over its inputs. `types` are the inputs that are type
    parameters. -/
def selfCalls (env : Environment) (sched : InductiveSchedule) (types : List Name) (depth : Nat := 2) :
    List Call := Id.run do
  let outs := sched.key.outputIndices
  let inputs := (sched.argNames.zipIdx.filter fun (_, i) => !outs.contains i).map (·.1)
  let mut out : List Call := []
  for (_, (steps, _)) in sched.baseSchedules ++ sched.recSchedules do
    -- drop the `MutRec`s: only calls to itself
    let own := steps.filter fun
      | .Check (.MutRec ..) _ | .SuchThat _ (.MutRec ..) _ | .Unconstrained _ (.MutRec ..) _ => false
      | _ => true
    for (_, args) in ruleCalls env inputs types own do
      let mut mat : Array (Array (Option Entry)) := Array.replicate inputs.length (Array.replicate inputs.length none)
      for (os, j) in args.zipIdx do
        for (i, d, ident) in os do
          if i < inputs.length && j < inputs.length then
            let e : Entry := { weight := cap depth d, ident }
            mat := mat.set! i (mat[i]!.set! j (some (match mat[i]![j]! with
              | some e' => e'.best e
              | none => e)))
      out := { caller := 0, callee := 0, m := mat } :: out
  return out

/-- Whether a mode's recursion on itself, if any, terminates by size change. -/
def selfTerminates (env : Environment) (sched : InductiveSchedule) (types : List Name) : Bool :=
  let calls := selfCalls env sched types
  calls.isEmpty || terminates 2 calls != some false

end Specimen.SizeChange
