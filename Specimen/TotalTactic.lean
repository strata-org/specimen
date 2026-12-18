import Lean
import Specimen.TotalFor

/-!
# Tactics for the total workers' laws

A total worker's body covers all of its relation's constructors, and the (←) law unfolds it once
per constructor, so a tactic that visits the whole term (`dsimp`, `split`) pays for the whole body
each time. These tactics only reduce the head of the goal's subject: the left side of a checker's
`body = true`, or the program `m` of an enumerator's `Holds m Q`.
-/

open Lean Meta Elab Tactic

namespace Specimen.TotalTactic

/-- A goal's or hypothesis's subject (`lhs` of `lhs = rhs`, `m` of `Holds m Q`), with the type that
    has another term in its place. -/
def subject? (ty : Expr) : Option (Expr × (Expr → Expr)) :=
  let ty := ty.headBeta
  let args := ty.getAppArgs
  if ty.isAppOfArity ``Eq 3 then some (args[1]!, fun x => mkAppN ty.getAppFn (args.set! 1 x))
  else if ty.isAppOfArity ``Specimen.LawfulHolds.Holds 8 then
    some (args[6]!, fun x => mkAppN ty.getAppFn (args.set! 6 x))
  else none

/-- `eq : s = s'`, the subject of `ty`: `ty` with `s'` in its place equals `ty`. -/
def subjectCongr (s : Expr) (rebuild : Expr → Expr) (eq : Expr) : MetaM Expr := do
  let f := Lean.mkLambda `x .default (← inferType s) (rebuild (.bvar 0))
  mkCongrArg f eq

/-- `lhs = rhs`'s left side reduced at its head (`whnfCore`: a `match` on a constructor, `let`,
    `fun` applied, a projection), the rest of it as it is. -/
syntax (name := specimenWhnf) "specimen_whnf" : tactic

@[tactic specimenWhnf] def evalSpecimenWhnf : Tactic := fun _ =>
  liftMetaTactic1 fun g => do
    let ty ← instantiateMVars (← g.getType)
    let some (lhs, rebuild) := subject? ty | throwError "specimen_whnf: not an equation or `Holds`"
    let lhs' ← whnfCore lhs
    if lhs' == lhs && ty.headBeta == ty then throwError "specimen_whnf: no progress"
    g.replaceTargetDefEq (rebuild lhs')

/-- `dite c t e = rhs`, `c` or `¬c` a hypothesis: the branch it selects. -/
syntax (name := specimenDite) "specimen_dite" : tactic

@[tactic specimenDite] def evalSpecimenDite : Tactic := fun _ =>
  liftMetaTactic1 fun g => g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (lhs, rebuild) := subject? ty | throwError "specimen_dite: not an equation or `Holds`"
    let lhs ← whnfCore lhs
    unless lhs.isAppOfArity ``dite 5 do throwError "specimen_dite: not a `dite`"
    let c := lhs.getArg! 1
    let t := lhs.getArg! 3
    let e := lhs.getArg! 4
    let find (p : Expr) : MetaM (Option Expr) := do
      -- an equation that holds by `rfl`
      if let some (_, a, b) := p.eq? then
        if ← withReducible (isDefEq a b) then return some (← mkEqRefl a)
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isDefEq d.type p then return some d.toExpr
      return none
    let step (eq br : Expr) : MetaM MVarId := do
      let g' ← mkFreshExprSyntheticOpaqueMVar (rebuild br)
      g.assign (← mkEqMPR (← subjectCongr lhs rebuild eq) g')
      return g'.mvarId!
    if let some h ← find c then
      return ← step (← mkAppOptM ``dif_pos #[c, lhs.getArg! 2, h, none, t, e]) (t.beta #[h])
    if let some h ← find (mkNot c) then
      return ← step (← mkAppOptM ``dif_neg #[c, lhs.getArg! 2, h, none, t, e]) (e.beta #[h])
    throwError "specimen_dite: neither the condition nor its negation is a hypothesis"

/-- Closes the goal by a hypothesis `false = true` or `Holds fail Q`. Unlike `contradiction`, it does
    not reduce the other hypotheses (such as `body = true`) to look for one. -/
syntax (name := specimenAbsurd) "specimen_absurd" : tactic

@[tactic specimenAbsurd] def evalSpecimenAbsurd : Tactic := fun _ =>
  liftMetaTactic fun g => g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isConstOf ``Bool.false && (ty.getArg! 2).isConstOf ``Bool.true then
        g.assign (← mkAbsurd (← g.getType) d.toExpr (mkConst ``Bool.false_ne_true))
        return []
      let ty := ty.headBeta
      if ty.isAppOfArity ``Specimen.LawfulHolds.Holds 8 then
        let a := ty.getAppArgs
        if (← whnfR a[6]!).isAppOf ``Specimen.Fail.fail then
          let nh := mkAppN (mkConst ``Specimen.LawfulHolds.holds_fail ty.getAppFn.constLevels!)
            #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[7]!]
          g.assign (← mkAbsurd (← g.getType) d.toExpr nh)
          return []
    throwError "specimen_absurd: no hypothesis `false = true` or `Holds fail _`"

/-- `h : lhs = rhs` with its left side reduced at its head. -/
syntax (name := specimenWhnfAt) "specimen_whnf" " at " ident : tactic

@[tactic specimenWhnfAt] def evalSpecimenWhnfAt : Tactic := fun stx => do
  let h ← getFVarId stx[2]
  liftMetaTactic1 fun g => g.withContext do
    let ty ← instantiateMVars (← h.getType)
    let some (lhs, rebuild) := subject? ty | throwError "specimen_whnf: not an equation or `Holds`"
    let lhs' ← whnfCore lhs
    if lhs' == lhs && ty.headBeta == ty then throwError "specimen_whnf: no progress"
    g.replaceLocalDeclDefEq h (rebuild lhs')

/-- `h : dite c t e = rhs`: a case for `c`, `h : t hc = rhs`, and one for `¬c`, `h : e hc = rhs`. -/
syntax (name := specimenDiteAt) "specimen_dite" " at " ident : tactic

@[tactic specimenDiteAt] def evalSpecimenDiteAt : Tactic := fun stx => do
  let h ← getFVarId stx[2]
  liftMetaTactic fun g => g.withContext do
    let ty ← instantiateMVars (← h.getType)
    let some (lhs0, rebuild) := subject? ty | throwError "specimen_dite: not an equation or `Holds`"
    let lhs ← whnfCore lhs0
    unless lhs.isAppOfArity ``dite 5 do throwError "specimen_dite: not a `dite`"
    let c := lhs.getArg! 1
    let inst := lhs.getArg! 2
    let t := lhs.getArg! 3
    let e := lhs.getArg! 4
    let (pos, neg) ← g.byCases c `hc
    let side (g : MVarId) (hc : FVarId) (dif : Name) (br : Expr) : MetaM MVarId := g.withContext do
      let eq ← mkAppOptM dif #[c, inst, mkFVar hc, none, t, e]
      let newTy := rebuild (br.beta #[mkFVar hc])
      let r ← g.replace h (← mkEqMP (← subjectCongr lhs rebuild eq) (mkFVar h)) newTy
      return r.mvarId
    return [← side pos.mvarId pos.fvarId ``dif_pos t, ← side neg.mvarId neg.fvarId ``dif_neg e]

/-- `apply C`, then its premises filled from the hypotheses, most constrained first: each time the
    premise with the fewest fitting hypotheses (`rfl` counts as one). Filling them in order can give a
    premise `P ?x` the hypothesis about the wrong value. -/
syntax (name := specimenApply) "specimen_apply " ident : tactic

@[tactic specimenApply] def evalSpecimenApply : Tactic := fun stx => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
  liftMetaTactic fun g => g.withContext do
    let goals ← g.apply (← mkConstWithFreshMVarLevels c)
    let fits (m : MVarId) : MetaM (List Expr) := m.withContext do
      let ty ← instantiateMVars (← m.getType)
      let mut out := []
      if let some (_, a, b) := ty.eq? then
        let s ← saveState
        if ← isDefEq a b then out := [← mkEqRefl a]
        s.restore
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let s ← saveState
        if ← isDefEq d.type ty then out := out ++ [d.toExpr]
        s.restore
      return out
    let mut pending := goals
    for _ in [:goals.length + 1] do
      pending ← pending.filterM fun m => return !(← m.isAssigned)
      let props ← pending.filterM fun m => do return (← isProp (← m.getType))
      if props.isEmpty then break
      let mut best : Option (MVarId × List Expr) := none
      for m in props do
        let fs ← fits m
        match best with
        | some (_, bs) => if fs.length < bs.length then best := some (m, fs)
        | none => best := some (m, fs)
      let some (m, fs) := best | break
      let some e := fs.head? | throwError "specimen_apply: no hypothesis fits{indentExpr (← m.getType)}"
      unless ← isDefEq (mkMVar m) e do throwError "specimen_apply: could not assign"
    pending.filterM fun m => return !(← m.isAssigned)

end Specimen.TotalTactic
