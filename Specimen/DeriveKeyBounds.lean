import Specimen.KeyDomain
import Specimen.FloorRegistry
import Specimen.DeriveRelationSummary
import Specimen.Correctness.FloorOf
import Specimen.Correctness.KeyDrawLaws

/-!
# Deriving key ranges and key capacities

* `derive_key_range name from B` discovers what `B` means (`derive_relation_summary`). When that is
  `lo ≤ x ∧ x < hi` for one argument `x`, at any position and over any key type with
  `Keys.Order`, it declares the instance `KeyRange (fun x => B …)` and records `x`'s position.
* `derive_key_capacity name for R keys i j using f` proves, by induction on `R`, that whenever `R`
  holds, its key interval `[arg i, arg j)` holds at least `f` keys, `f` read at the arguments it
  depends on. For a derived worker floor those come from `w.floorRelArgs`; any other function can
  name them with `reading [p, …]`; the proof unfolds it and closes each case by linear arithmetic.
  A hand-written floor is how to give a bound the derived floors miss. The bound is recorded for
  the emitter.

Neither command assumes an arity, an argument order, a number of outputs or `Nat` keys.
-/

open Lean Meta Elab Command Term

namespace Specimen

/-- Open the non-recursive premises of a capacity proof's case (the key range among them). -/
partial def openCapacityPremises : Tactic.TacticM Unit := do
  let rec go (g : MVarId) (fuel : Nat) : Tactic.TacticM (List MVarId) := g.withContext do
    if fuel = 0 then return [g]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if let some n := t.getAppFn.constName? then
        if n == ``Eq || n == ``HEq then continue
        if let some (.inductInfo info) := (← getEnv).find? n then
          if !info.isRec && info.ctors.length ≤ 1 then
            let cs ← g.cases d.fvarId
            let mut gs := []
            for c in cs do gs := gs ++ (← go c.mvarId (fuel - 1))
            return gs
    return [g]
  Tactic.replaceMainGoal (← go (← Tactic.getMainGoal) 20)

/-- Close one constructor's case of a capacity proof: open the non-recursive premises, then either
the derived-floor closer or, for a function given by hand, unfold it and finish with linear
arithmetic. -/
elab "key_capacity_close" f:(ident)? : tactic => do
  openCapacityPremises
  let unfoldF : TSyntax `tactic ← match f with
    | some f => let f : Ident := ⟨f.raw⟩; `(tactic| ((try simp only [$f:ident] at *); omega))
    | none => `(tactic| omega)
  Tactic.evalTactic (← `(tactic| all_goals
    (simp only [Keys.count_nat, Keys.count_int, Keys.count, Keys.toInt_nat, Keys.toInt_int] at *
     first | floor_close | $unfoldF:tactic)))

/-- The same for a block's fixpoint floor, every iterate at once (`floor_fix_close`). -/
elab "key_capacity_close_fix" : tactic => do
  openCapacityPremises
  Tactic.evalTactic (← `(tactic| all_goals
    (simp only [Keys.count_nat, Keys.count_int, Keys.count, Keys.toInt_nat, Keys.toInt_int] at *
     repeat' apply And.intro
     all_goals floor_fix_close)))

syntax (name := deriveKeyRange) "derive_key_range " ident " from " ident : command
syntax (name := deriveKeyCapacity) "derive_key_capacity " ident " for " ident &" keys " num num
  " using " ident (&" reading" " [" num,* "]")? : command

/-- A comparison as `(small, large, strict)`: `a ≤ b`, `a < b`, `b ≥ a` or `b > a`. -/
private def comparison? (e : Expr) : Option (Expr × Expr × Bool) :=
  if e.isAppOfArity ``LE.le 4 then some (e.getArg! 2, e.getArg! 3, false)
  else if e.isAppOfArity ``LT.lt 4 then some (e.getArg! 2, e.getArg! 3, true)
  else if e.isAppOfArity ``GE.ge 4 then some (e.getArg! 3, e.getArg! 2, false)
  else if e.isAppOfArity ``GT.gt 4 then some (e.getArg! 3, e.getArg! 2, true)
  else none

/-- The conjuncts of a proposition, however the `∧`s nest. -/
private partial def conjuncts (e : Expr) : MetaM (List Expr) := do
  -- Unfold only what is neither a conjunction nor a comparison (the summary's definition), so that
  -- `lo ≤ x` stays a comparison instead of reducing to its instance.
  let e ← instantiateMVars e
  if let some (a, b) := e.and? then return (← conjuncts a) ++ (← conjuncts b)
  if comparison? e |>.isSome then return [e]
  let e' ← whnf e
  if let some (a, b) := e'.and? then return (← conjuncts a) ++ (← conjuncts b)
  return [e]

/-- A meaning that is exactly two bounds on one argument `x`, a non-strict lower one and a strict
upper one, in any order and nesting: the position of `x`, and the bounds `lo` and `hi`. -/
private def rangeShape (xs : Array Expr) (rhs : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  let [a, b] ← conjuncts rhs | return none
  let some ca := comparison? a | return none
  let some cb := comparison? b | return none
  for (lower, upper) in [(ca, cb), (cb, ca)] do
    let (lo, x, s1) := lower
    let (x', hi, s2) := upper
    if s1 || !s2 || !(x == x') || !x.isFVar then continue
    let some j := xs.idxOf? x | continue
    if lo.containsFVar x.fvarId! || hi.containsFVar x.fvarId! then continue
    return some (j, lo, hi)
  return none

@[command_elab deriveKeyRange]
def elabKeyRange : CommandElab := fun stx => do
  let `(derive_key_range $id:ident from $rel:ident) := stx | throwUnsupportedSyntax
  let relName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo rel
  let layer := mkIdent (id.getId ++ `meaning)
  elabCommand (← `(command| derive_relation_summary $layer:ident from $rel:ident outputs []))
  let lawName := (← getCurrNamespace) ++ layer.getId ++ `relation_iff
  let instName := (← getCurrNamespace) ++ id.getId
  let keyPos ← liftTermElabM do
    let law ← mkConstWithFreshMVarLevels lawName
    forallTelescopeReducing (← inferType law) fun xs body => do
      let some (lhs, rhs) := body.iff? | throwError "{lawName} is not an equivalence"
      let some (j, lo, hi) ← rangeShape xs rhs
        | throwError "{relName} does not mean a range `lo ≤ x ∧ x < hi` of one of its arguments (bounds in any order): it means{indentExpr rhs}"
      let x := xs[j]!
      let others := xs.eraseIdxIfInBounds j
      let pred ← mkLambdaFVars #[x] lhs
      let exact ← withLocalDeclD `y (← inferType x) fun y => do
        let lawAt := mkAppN law (xs.set! j y)
        let lo' := lo.replaceFVar x y
        let hi' := hi.replaceFVar x y
        -- The meaning, in whatever order the summary left it, is the standard range form.
        let meaning := (← instantiateMVars (← inferType lawAt)).appArg!
        let standard ← mkAppM ``And #[← mkAppM ``LE.le #[lo', y], ← mkAppM ``LT.lt #[y, hi']]
        let reorder ← Term.elabTermEnsuringType
          (← `(by first | exact Iff.rfl | (simp only [ge_iff_le, gt_iff_lt, and_comm, and_assoc, and_left_comm])))
          (← mkAppM ``Iff #[meaning, standard])
        Term.synthesizeSyntheticMVarsNoPostponing
        let reorder ← instantiateMVars reorder
        if reorder.hasMVar || reorder.hasSorry then
          throwError "could not show the meaning of {relName} is the range{indentExpr standard}"
        let step ← mkAppM ``Keys.Order.interval_iff #[lo', y, hi']
        mkLambdaFVars #[y] (← mkAppM ``Iff.trans #[lawAt, ← mkAppM ``Iff.trans #[reorder, step]])
      let value ← mkAppOptM ``KeyRange.mk #[none, none, pred, lo, hi, exact]
      let ty ← inferType value
      let value ← instantiateMVars (← mkLambdaFVars others value)
      let ty ← instantiateMVars (← mkForallFVars others ty)
      addAndCompile <| .defnDecl {
        name := instName, levelParams := [], type := ty, value
        hints := .abbrev, safety := .safe }
      setReducibilityStatus instName .instanceReducible
      addInstance instName .global (eval_prio default)
      return j
  modifyEnv (FloorRegistry.rangeExt.addEntry · { rel := relName, keyPos })

@[command_elab deriveKeyCapacity]
def elabKeyCapacity : CommandElab := fun stx => do
  let `(derive_key_capacity $id:ident for $relId:ident keys $i:num $j:num using $floorId:ident
      $[reading [$ps,*]]?) := stx | throwUnsupportedSyntax
  let rel ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo relId
  let f ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo floorId
  let loPos := i.getNat
  let hiPos := j.getNat
  let floorPos ← match ps with
    | some ps => pure (ps.getElems.toList.map (·.getNat))
    | none =>
      let env ← getEnv
      match env.find? (f.getPrefix ++ `floorRelArgs) >>= (·.value?) >>= fun v => v.listLit? with
      | some (_, xs) => match xs.mapM fun x => x.nat? <|> x.rawNatLit? with
        | some ps => pure ps
        | none => throwError "could not read {f.getPrefix ++ `floorRelArgs}"
      | none => throwError "{f} is not a derived worker floor; say which arguments it reads with `reading [...]`"
  let name := (← getCurrNamespace) ++ id.getId
  -- A block's fixpoint floor (`W.floor := W.floorFix F`): prove every iterate's bound, by induction
  -- on the relation with the iterate generalized, then take `F`.
  let fixName := f.getPrefix ++ `floorFix
  let isFix := f.isStr && f.getString! == "floor" && (← getEnv).contains fixName
  -- The floors of every spec of `rel` in the block: a rule's floor reads its siblings', so the
  -- bound is proved for all of them together, `f`'s first.
  let members : List (Name × List Nat) ← if !isFix then pure [] else do
    let env ← getEnv
    let some entry := FloorRegistry.fixFloor? env f.getPrefix
      | throwError "{f.getPrefix} has a fixpoint floor but no recorded block"
    let others := entry.block.filterMap fun m =>
      if m == entry.worker then none else
      match FloorRegistry.fixFloor? env m with
      | some e => if e.rel == rel then some (m, e.relPos) else none
      | none => none
    pure ((entry.worker, floorPos) :: others)
  if isFix then
    let fixStatement ← liftTermElabM do
      let rc ← mkConstWithFreshMVarLevels rel
      let rty ← inferType rc
      withLocalDeclD `k (mkConst ``Nat) fun k =>
      forallTelescopeReducing rty fun xs result => do
        unless result.isProp do throwError "{rel} is not a relation"
        let some lo := xs[loPos]? | throwError "{rel} has no argument {loPos}"
        let some hi := xs[hiPos]? | throwError "{rel} has no argument {hiPos}"
        let count ← mkAppM ``Keys.count #[lo, hi]
        let bounds ← members.toArray.mapM fun (m, pos) => do
          let fc ← mkConstWithFreshMVarLevels (m ++ `floorFix)
          mkAppM ``LE.le #[mkAppN fc (#[k] ++ pos.toArray.filterMap (xs[·]?)), count]
        let bound := bounds.pop.foldr mkAnd bounds.back!
        mkForallFVars (#[k] ++ xs) (← mkArrow (mkAppN rc xs) bound)
    let fixProof ← liftTermElabM do
      let tactic ← `(by
        intro k
        intros
        rename_i evidence
        induction evidence generalizing k <;> key_capacity_close_fix)
      let proof ← Term.withoutErrToSorry <| elabTermEnsuringType tactic fixStatement
      synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      if proof.hasMVar || proof.hasSorry then throwError "key capacity proof did not close"
      pure proof
    liftTermElabM do
      let ty ← instantiateMVars fixStatement
      addDecl <| .thmDecl { name := name ++ `fixSound, levelParams := [], type := ty, value := fixProof }
  let statement ← liftTermElabM do
    let rc ← mkConstWithFreshMVarLevels rel
    let fc ← mkConstWithFreshMVarLevels f
    forallTelescopeReducing (← inferType rc) fun xs result => do
      unless result.isProp do throwError "{rel} is not a relation"
      let some lo := xs[loPos]? | throwError "{rel} has no argument {loPos}"
      let some hi := xs[hiPos]? | throwError "{rel} has no argument {hiPos}"
      let need := mkAppN fc (floorPos.toArray.filterMap (xs[·]?))
      let bound ← mkAppM ``LE.le #[need, ← mkAppM ``Keys.count #[lo, hi]]
      mkForallFVars xs (← mkArrow (mkAppN rc xs) bound)
  let proof ← liftTermElabM do
    if isFix then
      -- the iterate at the floor's fuel: `W.floor ins` unfolds to it
      let some flv := (← getConstInfo f).value? | throwError "{f} has no definition"
      let fuel ← lambdaTelescope flv fun _ b => pure b.getAppArgs[0]!
      let fixSound ← mkConstWithFreshMVarLevels (name ++ `fixSound)
      let pf ← forallTelescopeReducing statement fun xs _ => do
        let all := mkAppN fixSound (#[fuel] ++ xs)
        mkLambdaFVars xs (← if members.length > 1 then mkAppM ``And.left #[all] else pure all)
      check pf
      return ← instantiateMVars pf
    let tactic ← `(by
      intros
      rename_i evidence
      induction evidence <;> key_capacity_close $floorId)
    let proof ← Term.withoutErrToSorry <| elabTermEnsuringType tactic statement
    synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasMVar || proof.hasSorry then throwError "key capacity proof did not close"
    pure proof
  let sound := name ++ `sound
  liftTermElabM do
    addDecl <| .thmDecl { name := sound, levelParams := [], type := ← instantiateMVars statement, value := proof }
    enableRealizationsForConst sound
  modifyEnv (FloorRegistry.capacityExt.addEntry · { rel, loPos, hiPos, floor := f, floorPos, sound })

end Specimen
