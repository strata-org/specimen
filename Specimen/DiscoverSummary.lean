import Specimen.Correctness.RequirementTheory
import Lean

/-!
# Proof-producing summary discovery

`discover_summary name := fun inputs => constraints` normalizes a rule's feasibility predicate
using registered primitive transfer laws. It emits the discovered predicate and an exactness theorem;
the caller supplies no target summary. Unrecognized constraints are retained, not discarded.
-/

open Lean Meta Elab Command Term

namespace Specimen

initialize summaryRules : SimpExtension ← registerSimpAttr `summary_rule "exact backward transfer or normalization law used by discover_summary"

syntax (name := discoverSummary) "discover_summary " ident " := " term : command

/-- Normalize an already elaborated predicate, avoiding a lossy pretty-print/re-elaboration step. -/
def emitDiscoveredSummary (name : Name) (original : Expr) : TermElabM Unit := do
  let (ty, original, value, lawTy, law) ← do
    let original ← instantiateMVars original
    lambdaTelescope original fun xs body => do
      unless ← isProp body do throwError "discover_summary expects a predicate returning Prop"
      let ctx ← Simp.mkContext { failIfUnchanged := false }
        (simpTheorems := #[← getSimpTheorems, ← summaryRules.getTheorems])
        (congrTheorems := ← getSimpCongrTheorems)
      let (result, _) ← Meta.simp body ctx (simprocs := #[(← Simp.getSimprocs)])
      let eq ← result.getProof
      let law ← mkAppM ``Iff.of_eq #[eq]
      let value ← mkLambdaFVars xs result.expr
      let lawTy ← mkForallFVars xs (← mkAppM ``Iff #[body, result.expr])
      let law ← mkLambdaFVars xs law
      synthesizeSyntheticMVarsNoPostponing
      return (← instantiateMVars (← inferType original), ← instantiateMVars original,
        ← instantiateMVars value, ← instantiateMVars lawTy, ← instantiateMVars law)
  for e in [original, value, lawTy, law] do
    if e.hasMVar || e.hasSorry || e.hasFVar then
      throwError "summary contains an unresolved variable or admitted proof: {e}"
  let lps := (collectLevelParams {} ty).params.toList
  addDecl <| .defnDecl {
    name := name ++ `source, levelParams := lps, type := ty
    value := original, hints := .regular 0, safety := .safe }
  addDecl <| .defnDecl {
    name, levelParams := lps, type := ty
    value, hints := .regular 0, safety := .safe }
  addDecl <| .thmDecl { name := name ++ `exact, levelParams := lps, type := lawTy, value := law }
  enableRealizationsForConst (name ++ `source)
  enableRealizationsForConst name
  enableRealizationsForConst (name ++ `exact)
  logInfo m!"discovered {name}: {value}"

@[command_elab discoverSummary]
def elabDiscoverSummary : CommandElab := fun stx => do
  let `(discover_summary $id:ident := $source:term) := stx | throwUnsupportedSyntax
  let name := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let original ← elabTerm source none
    synthesizeSyntheticMVarsNoPostponing
    emitDiscoveredSummary name original

end Specimen
