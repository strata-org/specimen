import Lean

/-!
# Certificates for rules a floor leaves out

A derived floor `W.floor` may omit a rule whose recursive call is on an input that is not smaller
(an elimination rule, say), provided the floor is still at most that rule's cost. `floor_cert W.floor`
proves `W.floor ins ≤ c + W.floor args₁ + …` by unfolding the floor wherever it is applied to a
constructor term and finishing with `omega`.
-/

open Lean Meta Elab Tactic

/-- Proves `f ins ≤ rhs` for a floor `f`, unfolding `f` at each application to a constructor term. -/
elab "floor_cert " f:ident : tactic => withMainContext do
  let fn ← realizeGlobalConstNoOverloadWithInfo f
  let eqDef := mkIdent (fn ++ `eq_def)
  for _ in [:64] do
    let tgt ← instantiateMVars (← getMainTarget)
    let env ← getEnv
    let found := tgt.find? fun e =>
      e.isAppOf fn && e.getAppArgs.any fun a =>
        match a.getAppFn.constName? with
        | some c => env.isConstructor c
        | none => false
    let some app := found | break
    let args ← app.getAppArgs.mapM fun a => Term.exprToSyntax a
    evalTactic (← `(tactic| rw [$eqDef:ident $args*]))
    -- Named, not quoted: `minFloor` lives in Basalt, which is not imported here.
    let mf := mkIdent (Name.mkStr3 "Specimen" "SizeSplit" "minFloor")
    let mfa := mkIdent (Name.mkStr3 "Specimen" "SizeSplit" "minFloorAux")
    evalTactic (← `(tactic| try simp only [$mf:ident, $mfa:ident, Option.getD_some, Option.getD_none]))
  evalTactic (← `(tactic| ((try simp only [Nat.min_def]); repeat (first | omega | split))))
