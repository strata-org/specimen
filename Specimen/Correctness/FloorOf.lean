import Specimen.Correctness.SoundOf
import Specimen.Correctness.SplitLaws
import Specimen.Correctness.StepOf
import Specimen.Correctness.CheckSoundOf
import Specimen.Correctness.EnumSoundOf

/-!
# A derived floor is a lower bound

Under `specimen.deriveFloors` and `specimen.emitSound`, each derived generator worker `W` with a
derived floor gets

  `W.floorSound : ∀ fuel iS n ins, succObs.spec (W fuel iS n ins) (fun _ => W.floor ins ≤ n)`

— whatever it produces at size `n`, its floor is at most `n` — by fuel induction, the
walk over its body, and at each leaf `floor_close`: the rule the branch ran costs at most what its
split handed out.
-/

open Lean Meta Elab Tactic Term Command

namespace Specimen.Correctness

/-- Whether `w`'s floor is a block's fixpoint (`DeriveFloors.fixFloorCmds`): `w.floor` is then
`w.floorFix F`, and what is proved is every iterate's bound, `w.floorFixSound`. -/
def isFixFloor (env : Environment) (wN : Name) : Bool := env.contains (wN ++ `floorFix)

/-- The statement of `w.floorSound`; for a fixpoint floor, of `w.floorFixSound`:
`∀ fuel iS n ins, succObs.spec (W fuel iS n ins) (fun _ => ∀ k, W.floorFix k ins ≤ n)`. Every iterate
at once, so a rule's calls, which read the iterate before, are bounded by the callees' statements as
they are: no monotonicity in the iterations is needed. -/
def floorStatement (wN : Name) : TermElabM Expr := do
  -- At the worker's universe parameters; the floor's own are fixed by its arguments.
  let (wC, _) ← workerAtSGenParams wN
  let fl ← mkConstWithFreshMVarLevels (wN ++ `floor)
  forallTelescopeReducing (← inferType wC) fun xs _ => do
    let ins := xs.extract 3 xs.size
    -- the floor takes the inputs at its positions (`floorArgs`), when it records them
    let env ← getEnv
    let ins := match Specimen.floorArgPositions env wN with
      | some ps => ps.toArray.filterMap fun j => ins[j]?
      | none => ins
    let sz := xs[2]!
    let post ← withLocalDeclD `x (← inferType (mkAppN wC xs)).appArg! fun x => do
      if isFixFloor env wN then
        let fix ← mkConstWithFreshMVarLevels (wN ++ `floorFix)
        let all ← withLocalDeclD `k (Lean.mkConst ``Nat) fun k => do
          mkForallFVars #[k] (← mkAppM ``LE.le #[← mkAppM' fix (#[k] ++ ins), sz])
        mkLambdaFVars #[x] all
      else
        mkLambdaFVars #[x] (← mkAppM ``LE.le #[← mkAppM' fl ins, sz])
    let spec ← mkAppOptM ``Obs.spec #[none, none, none, none, none, none,
      some (Lean.mkConst ``succObs), none, some (mkAppN wC xs), some post]
    mkForallFVars xs spec

/-- A leaf of a fixpoint floor's proof: the goal is every iterate's bound. The `0`th iterate is `0`;
at `k + 1`, the facts about the calls, each for every iterate, are taken at `k`, which is what the
`k + 1`st iterate reads, and `floor_close` finishes as for a structural floor. -/
elab "floor_fix_close" : tactic => do
  -- The iterate, introduced already where the walk went under the `∀`: put it back to split on it.
  withMainContext do
    let tgt ← whnfR (← instantiateMVars (← getMainTarget))
    unless tgt.isForall do
      if tgt.isAppOfArity ``LE.le 4 then
        let k : Option Expr := (tgt.getArg! 2).getAppArgs[0]?
        if let some k := k then
          if k.isFVar then
            let (_, g) ← (← getMainGoal).revert #[k.fvarId!]
            replaceMainGoal [g]
  -- Unhygienic names, so the case's iterate can be found by name below.
  let kId := mkIdent `__fixK
  evalTactic (← `(tactic| intro $kId:ident))
  evalTactic (← `(tactic| rcases $kId:ident with _ | $kId:ident))
  let gs ← getGoals
  let mut rest := #[]
  for g in gs do
    setGoals [g]
    withMainContext do
      if let some kd := (← getLCtx).findFromUserName? `__fixK then
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let t ← instantiateMVars d.type
          if t.isForall && t.bindingDomain!.isConstOf ``Nat &&
              (t.bindingBody!.isAppOfArity ``LE.le 4 || t.bindingBody!.isAppOfArity ``And 2) then
            let h ← Term.exprToSyntax (mkFVar d.fvarId)
            let kk ← Term.exprToSyntax (mkFVar kd.fvarId)
            evalTactic (← `(tactic| have := $h $kk))
      let tgt ← whnfR (← instantiateMVars (← getMainTarget))
      let some fix := (tgt.getArg! 2).getAppFn.constName? | throwError "floor_fix_close: no floor"
      evalTactic (← `(tactic| first
        | (unfold $(mkIdent fix):ident; dsimp only; omega)
        | floor_close))
    rest := rest ++ (← getGoals)
  setGoals rest.toList

/-- `w.floorSound` from `w.floorFixSound`: the floor is the iterate at `specimen.floorFuel`. -/
def floorSoundOfFix (wN : Name) : TermElabM Unit := do
  let fixSound ← mkConstWithFreshMVarLevels (wN ++ `floorFixSound)
  let (wC, _) ← workerAtSGenParams wN
  let fl ← mkConstWithFreshMVarLevels (wN ++ `floor)
  let stmt ← forallTelescopeReducing (← inferType wC) fun xs _ => do
    let ins := xs.extract 3 xs.size
    let ins := match Specimen.floorArgPositions (← getEnv) wN with
      | some ps => ps.toArray.filterMap fun j => ins[j]?
      | none => ins
    let post ← withLocalDeclD `x (← inferType (mkAppN wC xs)).appArg! fun x => do
      mkLambdaFVars #[x] (← mkAppM ``LE.le #[← mkAppM' fl ins, xs[2]!])
    mkForallFVars xs (← mkAppOptM ``Obs.spec #[none, none, none, none, none, none,
      some (Lean.mkConst ``succObs), none, some (mkAppN wC xs), some post])
  let stmt ← instantiateMVars stmt
  -- The fuel the floor is the iterate at: `w.floor ins := w.floorFix F ins`.
  let some flv := (← getConstInfo (wN ++ `floor)).value? | throwError "{wN}.floor has no definition"
  let fuel ← lambdaTelescope flv fun _ b => do
    let some f := b.getAppArgs[0]? | throwError "{wN}.floor is not an iterate of {wN}.floorFix"
    pure f
  -- Each success's bound holds at every iterate, so at `F`; `w.floor` unfolds to that iterate.
  let pf ← forallTelescopeReducing stmt fun xs body => do
    let hfix := mkAppN fixSound xs
    forallTelescopeReducing (← whnf body) fun ys _ =>
      mkLambdaFVars (xs ++ ys) (mkApp (mkAppN hfix ys) fuel)
  let pf ← instantiateMVars pf
  check pf
  let lps := (collectLevelParams {} stmt).params.toList
  addDecl <| .thmDecl { name := wN ++ `floorSound, levelParams := lps, type := stmt, value := pf }

/-- Prove the floors of the workers `ws` (one block, mutual or not) lower bounds together: one fuel
induction over the conjunction of their statements, as `#specimen_sound` does. -/
def proveFloorSounds (ws : Array Name) : TermElabM Unit := do
  for w in ws do specimenBody w
  let fix := ws.all (isFixFloor (← getEnv))
  let suffix := if fix then `floorFixSound else `floorSound
  let leaf ← if fix then `(tactic| floor_fix_close) else `(tactic| floor_close)
  let stmts ← ws.mapM fun w => do instantiateMVars (← floorStatement w)
  let conj ← withLocalDeclD `fuel (Lean.mkConst ``Nat) fun fuel => do
    let parts := stmts.map fun st => st.bindingBody!.instantiate1 fuel
    let c := parts.pop.foldr (fun p acc => mkAnd p acc) parts.back!
    mkForallFVars #[fuel] c
  let k := ws.size
  let holes : Array Term ← (List.replicate k ()).toArray.mapM fun _ => `(?_)
  -- The unfolding equation, not `eq_1`: that would have Lean derive every equation of the worker,
  -- splitting each of its `match`es, which on a body like Cedar's `HasType` takes minutes.
  let eq1s : Array Ident ← ws.mapM fun w => do
    let some e ← getUnfoldEqnFor? w (nonRec := true) | throwError "no unfolding equation for {w}"
    pure (mkIdent e)
  let eqBodies : Array Ident := ws.map (mkIdent <| · ++ `eq_body)
  let bodies : Array Ident := ws.map (mkIdent <| · ++ `body)
  let ihs : Array (TSyntax `rcasesPat) ← (Array.range k).mapM fun i =>
    `(rcasesPat| $(mkIdent (Name.mkSimple s!"ih{i}")):ident)
  let tac ← if k == 1 then `(by
      intro fuel
      induction fuel with
      | zero => intros; timed "rw" (first $[| rw [$eq1s:ident]]*); timed "walk" walk
      | succ f ih =>
        intro iS n
        intros
        timed "rw" (first $[| rw [$eqBodies:ident]]*)
        timed "delta" (first $[| delta $bodies:ident]*)
        cases n <;> timed "walk" walk <;> timed "floor_close" $leaf:tactic)
    else `(by
      intro fuel
      induction fuel with
      | zero => refine ⟨$holes,*⟩ <;> intros <;> timed "rw" (first $[| rw [$eq1s:ident]]*) <;>
          timed "walk" walk
      | succ f ih =>
        obtain ⟨$ihs,*⟩ := ih
        refine ⟨$holes,*⟩ <;> intro iS n <;> intros <;> timed "rw" (first $[| rw [$eqBodies:ident]]*) <;>
          timed "delta" (first $[| delta $bodies:ident]*) <;> cases n <;> timed "walk" walk <;>
          timed "floor_close" $leaf:tactic)
  let pf ← Term.withoutErrToSorry do
    let pf ← elabTermEnsuringType tac conj
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars pf
  reportTacticTimes "floor"
  if pf.hasMVar || pf.hasSorry then throwError "the proof did not close"
  let conj ← instantiateMVars conj
  let blockName := ws[0]! ++ (suffix.appendAfter "_block")
  let lps := (collectLevelParams {} conj).params.toList
  addDecl <| .thmDecl { name := blockName, levelParams := lps, type := conj, value := pf }
  for i in [:k] do
    let stmt := stmts[i]!
    let v ← forallTelescope stmt fun xs _ => do
      let mut e := mkApp (Lean.mkConst blockName (lps.map mkLevelParam)) xs[0]!
      if k > 1 then
        for _ in [:i] do e ← mkAppM ``And.right #[e]
        if i < k - 1 then e ← mkAppM ``And.left #[e]
      mkLambdaFVars xs (mkAppN e (xs.extract 1 xs.size))
    addDecl <| .thmDecl { name := ws[i]! ++ suffix, levelParams := lps, type := stmt, value := v }
  if fix then
    for w in ws do floorSoundOfFix w

/-- `proveFloorSounds`, each worker's base case and step a theorem of its own, which Lean proves in
parallel (`specimen.parallelProofs`); `false`, having done nothing, for statements with universe
parameters. -/
def proveFloorSoundsParallel (ws : Array Name) : CommandElabM Bool := do
  -- No equations made here: each proof rewrites by its worker's reserved `eq_def`, generated where
  -- first needed, off the main thread.
  let (stmts, eq1s) ← liftTermElabM do
    let stmts ← ws.mapM fun w => do instantiateMVars (← floorStatement w)
    return (stmts, ws.map (· ++ `eq_def))
  unless stmts.all (collectLevelParams {} · |>.params.isEmpty) do return false
  let k := ws.size
  let fix := ws.all (isFixFloor (← getEnv))
  let suffix := if fix then `floorFixSound else `floorSound
  let leaf ← if fix then `(tactic| floor_fix_close) else `(tactic| floor_close)
  let ihs : Array (TSyntax `rcasesPat) ← (Array.range k).mapM fun i =>
    `(rcasesPat| $(mkIdent (Name.mkSimple s!"ih{i}")):ident)
  let ih := mkIdent `ih
  let block := ws[0]! ++ (suffix.appendAfter "_block")
  let named := (Array.range k).map fun i => (ws[i]!, stmts[i]!)
  proveBlockParallel named "floorSound" block
    (fun i => `(tactic| (intros; rw [$(mkIdent eq1s[i]!):ident]; walk)))
    (fun i => do
      let eq := mkIdent eq1s[i]!
      let split ← if k == 1 then `(tactic| skip) else `(tactic| obtain ⟨$ihs,*⟩ := $ih:ident)
      `(tactic| (
        $split:tactic
        intro iS n
        intros
        rw [$eq:ident]
        cases n <;> walk <;> $leaf:tactic)))
  liftTermElabM <| splitBlock block [] named suffix
  if fix then liftTermElabM do for w in ws do floorSoundOfFix w
  return true

def proveFloorSound (wN : Name) : TermElabM Unit := proveFloorSounds #[wN]

initialize specimenFloorHook.set <| some fun gens => do
  -- TEMPORARY (timing): skip the floors' proofs
  if (← IO.getEnv "SPECIMEN_SKIP_FLOOR_PROOFS").isSome then return
  try
    if Lean.Option.get (← getOptions) specimen.parallelProofs && (← IO.getEnv "SPECIMEN_PAR_NO_FLOOR").isNone then
      if ← proveFloorSoundsParallel (gens.map (·.1)) then return
    liftTermElabM (proveFloorSounds (gens.map (·.1)))
  catch e =>
    timerLog s!"    floor error: {(← e.toMessageData.toString).take 1500}"
    logWarning m!"specimen.deriveFloors: \
    {", ".intercalate (gens.toList.map (toString ·.1))} floors not proved lower bounds: {e.toMessageData}"

end Specimen.Correctness
