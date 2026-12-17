import Specimen.Correctness.SplitLaws
import Specimen.Correctness.SoundOf

/-!
# The floor of a split

A derived floor (`specimen.deriveFloors`) is the least cost of the rules that apply (`minFloor`);
`floor_close` proves a call's part of a split at least the floor of the worker it calls.
-/

namespace Specimen.Correctness

open Specimen.SizeSplit

theorem minFloorAux_le : ∀ {cs : List (Option Nat)} {c : Nat}, some c ∈ cs →
    ∃ m, minFloor.minFloorAux cs = some m ∧ m ≤ c
  | [], _, h => by simp at h
  | none :: cs, c, h => by
    simp only [List.mem_cons, reduceCtorEq, false_or] at h
    simpa [minFloor.minFloorAux] using minFloorAux_le h
  | some d :: cs, c, h => by
    simp only [minFloor.minFloorAux]
    rcases List.mem_cons.mp h with h | h
    · cases h; split <;> simp_all
    · obtain ⟨m, hm, hle⟩ := minFloorAux_le h
      simp only [hm, Option.some.injEq, exists_eq_left']; omega

/-- **A rule's cost bounds the floor**: the floor is the least cost of the rules that apply. -/
theorem minFloor_le {cs : List (Option Nat)} {c : Nat} (h : some c ∈ cs) : minFloor cs ≤ c := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    rcases d with _ | d
    · simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact ih h
    · simp only [minFloor]
      rcases List.mem_cons.mp h with h | h
      · cases h; split <;> simp_all
      · obtain ⟨m, hm, hle⟩ := minFloorAux_le h
        simp only [hm]; omega

end Specimen.Correctness

namespace Specimen.Correctness

open Specimen.SizeSplit Lean Meta Elab Tactic

theorem minFloor_le_of_exists {cs : List (Option Nat)} {n : Nat} (h : ∃ c, some c ∈ cs ∧ c ≤ n) :
    minFloor cs ≤ n := let ⟨_, hc, hle⟩ := h; Nat.le_trans (minFloor_le hc) hle

/-- The parts at the first `k` positions add up to at most the whole. -/
theorem sizeAt_range_sum_le : ∀ (ps : List Nat) (k : Nat), ((List.range k).map (sizeAt ps)).sum ≤ ps.sum
  | [], k => by
    have : (List.range k).map (sizeAt []) = (List.range k).map (fun _ => 0) :=
      List.map_congr_left fun _ _ => rfl
    rw [this]; simp
  | a :: ps, 0 => by simp
  | a :: ps, k + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.sum_cons]
    have h := sizeAt_range_sum_le ps k
    have : (List.map (sizeAt (a :: ps) ∘ Nat.succ) (List.range k)) = (List.range k).map (sizeAt ps) := by
      simp [Function.comp_def, sizeAt]
    rw [this]
    simp only [sizeAt, List.getD_cons_zero]
    omega

/-- The subterms of `t` satisfying `p`, outside binders: under one, a term mentions the bound
variable. -/
def subtermsOutsideBinders (p : Expr → Bool) (t : Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  let mut todo : List Expr := [t]
  -- Each distinct subterm once: a derived body shares its subterms heavily.
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if e.hasLooseBVars || seen.contains e then continue
    seen := seen.insert e
    if p e then out := out.push e
    match e with
    | .app f a => todo := f :: a :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  return out

open Lean Meta Elab Tactic in
/-- Each floor application in a hypothesis, in the goal's form of it where the two are definitionally
equal: a callee's floor at inputs a branch matched apart and built back (`{ ets := Map.mk c.1.1, … }`)
and at the inputs themselves are one quantity, of which `omega` would see two. -/
def alignFloorAtoms : TacticM Unit := withMainContext do
  let isFloor (e : Expr) : Bool := match e.getAppFn.constName? with
    | some (.str _ "floor") => true
    | _ => false
  -- Only those outside binders: under one, an application mentions the bound variable.
  let mut tgts := subtermsOutsideBinders isFloor (← instantiateMVars (← getMainTarget))
  -- Hypotheses can also disagree among themselves when the goal has neither form: the first form met
  -- is kept.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    for e in subtermsOutsideBinders isFloor t do
      unless tgts.contains e do tgts := tgts.push e
  if tgts.isEmpty then return
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    -- Only the applications outside binders can be one of `tgts`; a hypothesis with none (an induction
    -- hypothesis, say, which is all binders) is left alone, unwalked.
    let mut repl : Array (Expr × Expr) := #[]
    for e in subtermsOutsideBinders isFloor t do
      if tgts.contains e then continue
      for tg in tgts do
        if e.getAppFn == tg.getAppFn then
          if ← withNewMCtxDepth (isDefEq e tg) then
            repl := repl.push (e, tg)
            break
    if repl.isEmpty then continue
    let t' := t.replace fun x => (repl.find? (·.1 == x)).map (·.2)
    -- A copy at the end of the context: the goal's form may mention what was introduced after `d`.
    let (_, g') ← (← g.assert (← mkFreshUserName `haligned) t' (mkFVar d.fvarId)).intro1
    g := g'
  replaceMainGoal [g]

/-- A proof of `prop` (a relation or its negation) by a `@[specimen_check]` law, whose premise comes
    from the hypotheses up to Boolean negation. -/
def byCheckLawProof (prop : Expr) : TacticM (Option Expr) := do
  for l in (specimenCheckExt.getState (← getEnv)).toArray do
    let saved ← saveState
    let pv ← mkFreshExprMVar prop
    let ok ← try
        let gs ← Lean.Elab.Tactic.run pv.mvarId! (Lean.Elab.Tactic.withoutRecover (evalTactic (← `(tactic|
          (apply $(mkIdent l):ident
           all_goals first
             | assumption
             | (simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.not_eq_true',
                  Bool.not_eq_false'] at *; assumption)
             | (simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.not_eq_true',
                  Bool.not_eq_false']; assumption))))))
        pure gs.isEmpty
      catch _ => pure false
    if ok then
      let pf ← instantiateMVars pv
      unless pf.hasMVar || pf.hasSorry do return some pf
    saved.restore
  return none

/-- Close `W.floor ins ≤ n` by one of `fl`'s certificates `fl.cert_i` (a rule left out of the floor
    because it calls the relation at an input not smaller), then `omega` over the calls' floors. -/
def floorByCert (fl : Name) : TacticM Bool := do
  let env ← getEnv
  let mut i := 0
  while env.contains (fl ++ Name.mkSimple s!"cert_{i}") do
    let cN := fl ++ Name.mkSimple s!"cert_{i}"
    i := i + 1
    let saved ← saveState
    if ← withMainContext (try floorByCertAt fl cN catch _ => pure false) then return true
    saved.restore
  return false
where
  floorByCertAt (fl cN : Name) : TacticM Bool := do
    let g ← getMainGoal
    let tgt ← whnfR (← instantiateMVars (← g.getType))
    unless tgt.isAppOfArity ``LE.le 4 do return false
    let (xs, _, cty) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels cN))
    let cty ← whnfR cty
    unless ← isDefEq (cty.getArg! 2) (tgt.getArg! 2) do return false
    -- the certificate's other variables (an input the rule's call drew) from the hypotheses bounding
    -- the calls' floors
    for app in subtermsOutsideBinders (·.isAppOf fl) (← instantiateMVars (cty.getArg! 3)) do
      if !(← instantiateMVars app).hasMVar then continue
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``LE.le 4 && (t.getArg! 2).isAppOf fl then
          let s ← saveState
          unless ← isDefEq app (t.getArg! 2) do s.restore
          if !(← instantiateMVars app).hasMVar then break
    let pf ← instantiateMVars (mkAppN (← mkConstWithFreshMVarLevels cN) xs)
    if pf.hasMVar then return false
    let rest ← mkFreshExprMVar (← mkAppM ``LE.le #[cty.getArg! 3, tgt.getArg! 3])
    g.assign (← mkAppM ``Nat.le_trans #[pf, rest])
    replaceMainGoal [rest.mvarId!]
    -- the certificate's floors may be at an input in another form than the hypotheses' (a callee's
    -- floor at inputs matched apart and built back): one quantity, which `omega` would read as two
    alignFloorAtoms
    evalTactic (← `(tactic| omega))
    return (← getUnsolvedGoals).isEmpty

/-- The conditions of the `ite`s in `t`, under binders too. A plain walk: `Meta.forEachExpr` would
    open binders with fresh variables, which would then escape; a condition under a binder has loose
    bound variables instead. -/
def iteConds (t : Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  let mut todo : List Expr := [t]
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if e.isAppOfArity ``ite 5 then out := out.push (e.getArg! 1)
    match e with
    | .app f a => todo := f :: a :: todo
    | .mdata _ b => todo := b :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .letE _ t v b _ => todo := t :: v :: b :: todo
    | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return out

/-- `prop` by `decide`, if it closes. -/
def byDecide? (prop : Expr) : TacticM (Option Expr) := do
  let pv ← mkFreshExprMVar prop
  let ok ← try
      let gs ← Lean.Elab.Tactic.run pv.mvarId! (Lean.Elab.Tactic.withoutRecover
        (evalTactic (← `(tactic| decide))))
      pure gs.isEmpty
    catch _ => pure false
  if ok then return some (← instantiateMVars pv) else return none

/-- A proof that a floor's guard `c` holds or fails, for `simp` to reduce the `ite` by. -/
def guardProof? (c : Expr) : TacticM (Option Term) := do
  if c.hasLooseBVars then return none
  let c' ← whnfR c
  -- `TotalFor.nonempty (P := p) = true`, by a hypothesis `p x`
  if c'.isAppOfArity ``Eq 3 && (c'.getArg! 1).isAppOfArity ``Specimen.TotalFor.nonempty 3 then
    let ne := c'.getArg! 1
    let p := ne.getArg! 1
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let x ← mkFreshExprMVar (ne.getArg! 0)
      let s ← saveState
      if ← isDefEq d.type (p.beta #[x]) then
        let pf ← mkAppOptM ``Specimen.TotalFor.nonempty_of
          #[ne.getArg! 0, p, ne.getArg! 2, ← instantiateMVars x, d.toExpr]
        return some (← Term.exprToSyntax pf)
      s.restore
    -- a premise pinning its value (`x = c`): `c` is a witness, by `rfl`; the branch's hypothesis
    -- stating it is gone once `subst_vars` has run
    let x ← mkFreshExprMVar (ne.getArg! 0)
    let px ← whnfR (p.beta #[x])
    if px.isAppOfArity ``Eq 3 then
      let s ← saveState
      if ← isDefEq (px.getArg! 1) (px.getArg! 2) then
        let pf ← mkAppOptM ``Specimen.TotalFor.nonempty_of
          #[ne.getArg! 0, p, ne.getArg! 2, ← instantiateMVars x, ← mkEqRefl (← instantiateMVars (px.getArg! 1))]
        return some (← Term.exprToSyntax pf)
      s.restore
    return none
  unless ← isProp c do return none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDefEq d.type c then return some (← Term.exprToSyntax d.toExpr)
  -- a closed guard (`NotFf .anyBool`): decided outright
  if !c.hasFVar && !c.hasMVar then
    for prop in [c, mkNot c] do
      if let some pf ← byDecide? prop then return some (← Term.exprToSyntax pf)
  -- a guard decided by a hand-written checker's test (`(c.any …) = false`): by its law
  for prop in [c, mkNot c] do
    if let some pf ← byCheckLawProof prop then return some (← Term.exprToSyntax pf)
  -- a guard a derived checker accepted (`decOpt P n = .ok true`, the branch's hypothesis): by the
  -- checker's soundness, its instance read as the worker it runs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := t.getArg! 1
    unless lhs.isAppOf ``DecOpt.decOpt && lhs.getAppNumArgs ≥ 3 do continue
    let s ← saveState
    unless ← isDefEq (lhs.getArg! 0) c do s.restore; continue
    let w ← whnfR lhs
    let some wN := w.getAppFn.constName? | s.restore; continue
    let law := wN ++ `checkSound
    unless (← getEnv).contains law do s.restore; continue
    let lc ← mkConstWithFreshMVarLevels law
    let (xs, _, body) ← forallMetaTelescopeReducing (← inferType lc)
    if xs.isEmpty then s.restore; continue
    let hyp := xs.back!
    if ← isDefEq (← inferType hyp) (← mkEq w (t.getArg! 2)) then
      hyp.mvarId!.assign d.toExpr
      if ← isDefEq body c then
        let pf ← instantiateMVars (mkAppN lc xs)
        unless pf.hasMVar do return some (← Term.exprToSyntax pf)
    s.restore
  return none

/-- A leaf of a floor's lower bound, `W.floor ins ≤ n`: some rule that applies costs at most `n`, given
the floors of the calls the branch made and what its split drew. -/
elab "floor_close_core" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``LE.le 4 do throwError "floor_close: not a bound"
  let some fl := (ty.getArg! 2).getAppFn.constName? | throwError "floor_close: no floor"
  -- the split's parts add up to at most the whole
  let mut m := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``LE.le 4 && (t.getArg! 2).isAppOf ``List.sum && (t.getArg! 2).getAppArgs.back!.isFVar then
      let ps := (t.getArg! 2).getAppArgs.back!
      -- every part the goal or a hypothesis reads (`sizeAt ps i`, or unfolded `ps.getD i 0`), and
      -- the first 8 besides
      let reach ← IO.mkRef 8
      for e in #[← g.getType] ++ (← getLCtx).foldl (fun acc d => acc.push d.type) #[] do
        (← instantiateMVars e).forEach fun e => do
          let pos? := if e.isAppOfArity ``sizeAt 2 && e.appFn!.appArg! == ps then e.appArg!.nat?
            else if e.isAppOfArity ``List.getD 4 && e.getArg! 1 == ps then (e.getArg! 2).nat?
            else none
          if let some i := pos? then reach.modify (max · (i + 1))
      let pf ← m.withContext (mkAppM ``sizeAt_range_sum_le #[ps, mkNatLit (← reach.get)])
      let (_, m') ← (← m.assert `hps (← m.withContext (inferType pf)) pf).intro1P
      m := m'
  -- `omega` alone; else unfold the floor, and `omega` or the rule `minFloor_le_of_exists` picks
  let closes (label : String) (tac : TSyntax `tactic) : TacticM Bool := timeIn label do
    let saved ← saveState
    try
      evalTactic tac
      if (← getUnsolvedGoals).isEmpty then return true
      saved.restore; return false
    catch _ => saved.restore; return false
  let r ← Lean.Elab.Tactic.run m do
    -- the parts' sum, term by term, for `omega`
    evalTactic (← `(tactic| try simp only [List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, List.nil_append,
      List.singleton_append, Nat.add_zero, Nat.zero_add] at $(mkIdent `hps):ident))
    if ← closes "floor_close.omega" (← `(tactic| omega)) then return
    -- A rule the floor leaves out (`DeriveFloors.floorCmd`): by its certificate.
    if ← floorByCert fl then return
    -- A guard the branch passed (`decide (x = c) = true`), as the equation it decided, substituted:
    -- the floor's guard on it then reduces.
    evalTactic (← `(tactic| try simp only [decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_eq_eq_not, Bool.not_true] at *))
    evalTactic (← `(tactic| try subst_vars))
    -- The floor's unfolding equation holds at any inputs, where its equation lemmas need each input
    -- in the form of some rule's pattern; the rules' matches that the inputs decide are then reduced.
    timeIn "floor_close.unfold" (evalTactic (← `(tactic|
      first
        | (unfold $(mkIdent fl):ident; try dsimp only; try simp only [↓reduceIte])
        | simp only [$(mkIdent fl):ident]
        | skip)))
    timeIn "floor_close.align" alignFloorAtoms
    -- A guard `subst_vars` made trivial (`b = b`), and the guards the branch passed (`x = y`, where
    -- `subst_vars` cannot substitute it): the floor's guard on each reduces.
    evalTactic (← `(tactic| try simp only [eq_self_iff_true, ↓reduceIte] at ⊢))
    withMainContext do
      let mut ids : Array Term := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``Eq 3 && (← isProp t) then
          ids := ids.push (← `(if_pos $(← Term.exprToSyntax (mkFVar d.fvarId))))
      unless ids.isEmpty do
        evalTactic (← `(tactic| try simp only [$[$ids:term],*] at ⊢))
    -- A rule's guard on a premise (`specimen.preferTotal`), proved and reduced.
    withMainContext do
      let pfs ← (iteConds (← instantiateMVars (← getMainTarget))).filterMapM guardProof?
      unless pfs.isEmpty do
        evalTactic (← `(tactic| try simp only [$[$pfs:term],*, ↓reduceIte, ite_true] at ⊢))
    -- The guards the branch refuted (`¬ x = y`): the floor's guard on each reduces.
    withMainContext do
      let mut ids : Array Term := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``Not 1 && t.appArg!.isAppOfArity ``Eq 3 then ids := ids.push (← Term.exprToSyntax (mkFVar d.fvarId))
      unless ids.isEmpty do
        evalTactic (← `(tactic| try simp only [$[$ids:term],*, ↓reduceIte, if_false] at ⊢))
    if ← closes "floor_close.omega2" (← `(tactic| omega)) then return
    -- One rule's cost, a literal `some c`, at most the size: the others, even unreduced, need not be.
    let tgt ← whnfR (← instantiateMVars (← getMainTarget))
    if tgt.isAppOfArity ``LE.le 4 then
      let lhs := tgt.getArg! 2
      if lhs.isAppOfArity ``minFloor 1 then
        if let some (_, elems) := lhs.appArg!.listLit? then
          for e in elems do
            unless e.isAppOfArity ``Option.some 2 do continue
            let c ← Term.exprToSyntax e.appArg!
            if ← closes "floor_close.pick" (← `(tactic|
                -- Its obligations as goals, not nested `by` blocks: in a proof elaborated in
                -- parallel, a nested block is a task of its own, whose failure this would not see.
                (refine Nat.le_trans (minFloor_le (c := $c) ?_) ?_
                 all_goals first | (simp; done) | omega))) then return
    let g ← getMainGoal
    try timeIn "floor_close.exists" (evalTactic (← `(tactic| (
      apply minFloor_le_of_exists
      simp only [List.mem_cons, List.mem_nil_iff, or_false, reduceCtorEq, false_or,
        Option.some.injEq, exists_eq_or_imp, exists_eq_left, exists_false, List.range_succ,
        List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, List.nil_append, List.singleton_append] at *
      omega))))
    catch e =>
      -- The goal and the leaf's own hypotheses: the induction hypotheses and callee laws (`∀ …`)
      -- would fill the log.
      let shown ← g.withContext do
        let mut out := ""
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if (← instantiateMVars d.type).isForall then continue
          out := out ++ s!"{d.userName} : {← Meta.ppExpr d.type}\n"
        out := out ++ s!"⊢ {← Meta.ppExpr (← g.getType)}"
        -- the rules of the floor that cost something: the rest are `none`
        let tgt ← whnfR (← instantiateMVars (← g.getType))
        if tgt.isAppOfArity ``LE.le 4 && (tgt.getArg! 2).isAppOfArity ``minFloor 1 then
          if let some (_, elems) := (tgt.getArg! 2).appArg!.listLit? then
            for e in elems do
              unless e.isAppOfArity ``Option.none 1 do out := out ++ s!"\n  rule: {← Meta.ppExpr e}"
        return out
      timerLog s!"  floor_close FAILED:\n{shown.take 6000}"
      throw e
  replaceMainGoal r

/-- `floor_close_core`; failing that, the goal's enumeration-typed variables split (the floor's rules
    each need one of their values), and each case closed in turn. -/
elab "floor_close" : tactic => withMainContext do
  let saved ← saveState
  try evalTactic (← `(tactic| floor_close_core))
  catch ex =>
    -- the goal as it was: a failed attempt leaves goals whose variables the split cannot name
    saved.restore
    let g ← getMainGoal
    -- the floor's matches on them show only once it is unfolded, so take any in the goal
    let enums ← g.withContext do
      let lctx ← getLCtx
      let r ← IO.mkRef (#[] : Array FVarId)
      Meta.forEachExpr (← instantiateMVars (← g.getType)) fun d => do
        let .fvar x := d | return
        unless lctx.contains x do return
        if (← r.get).contains x then return
        if ← isEnumType (← inferType d) then r.modify (·.push x)
      -- and the inputs of a small non-recursive inductive type with fields (`Qualified`: `optional`
      -- or `required`), which the floor's rules' patterns take apart: each constructor's case reduces
      -- the matches, which show only once the floor is unfolded
      Meta.forEachExpr (← instantiateMVars (← g.getType)) fun d => do
        let .fvar x := d | return
        unless lctx.contains x do return
        if (← r.get).contains x then return
        if let some (.inductInfo iv) := (← whnfR (← inferType d)).getAppFn.constName?.bind ((← getEnv).find? ·) then
          if iv.numIndices == 0 && !iv.isRec && iv.ctors.length ≥ 2 && iv.ctors.length ≤ 4 then
            r.modify (·.push x)
      r.get
    if enums.isEmpty then throw ex
    for g in ← casesEach g enums do
      setGoals [g]
      try evalTactic (← `(tactic| floor_close_core))
      catch _ => saved.restore; throw ex
    setGoals []

end Specimen.Correctness
