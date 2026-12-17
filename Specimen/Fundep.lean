import Lean

/-!
# Functional dependencies (`[specimen_fundep]`)

A lemma

```
@[specimen_fundep] theorem R_unique … : R a₁ … aₙ → R b₁ … bₙ → aⱼ = bⱼ
```

says that `R`'s arguments at the positions where the two premises share a variable (the
determinants) fix its arguments at the positions the conclusion equates (the dependents). Side
hypotheses before the two premises are allowed. The conclusion may be a conjunction of such
equalities, or of another relation `E aⱼ bⱼ` (an equivalence): those dependents are fixed only up to
`E`.

Under `specimen.fundep`, a generator's rule is read with the variables its inputs determine: those of
the conclusion's inputs, and the dependents of each premise whose determinants are determined. A
premise whose determinants are determined has each argument it fixes exactly (`=`) made an output
(`a = id v` checks the original), and rules of a trie leaf that start with the same call share it.
-/

open Lean Meta

namespace Specimen.Fundep

initialize fundepAttr : TagAttribute ←
  registerTagAttribute `specimen_fundep
    "a functional dependency `R a… → R b… → aⱼ = bⱼ` of a relation's arguments, for Specimen's schedules"

/-- A declared dependency of a relation: the determinant positions and the dependent ones. -/
structure Dep where
  rel : Name
  determinants : List Nat
  dependents : List Nat
  /-- The dependents the lemma equates (`=`); the others it relates by an equivalence, so they are
      determined only up to it. -/
  exact : List Nat
  deriving BEq, Repr, Inhabited

/-- The equalities of a conclusion `a = b ∧ …`. -/
partial def eqsOf (e : Expr) : List (Expr × Expr × Bool) :=
  if e.isAppOfArity ``And 2 then eqsOf e.appFn!.appArg! ++ eqsOf e.appArg!
  else if e.isAppOfArity ``Eq 3 then [(e.appFn!.appArg!, e.appArg!, true)]
  -- any other relation of the two values, read as an equivalence they are determined up to
  else if e.isApp && e.appFn!.isApp then [(e.appFn!.appArg!, e.appArg!, false)]
  else []

/-- The dependency a lemma states, or an error saying why it is not one. -/
def depOf (n : Name) : MetaM Dep := do
  let ci ← getConstInfo n
  forallTelescopeReducing ci.type fun xs concl => do
    let hyps ← xs.filterM fun x => do return (← inferType (← inferType x)).isProp
    let tys ← hyps.mapM fun h => do return (← instantiateMVars (← inferType h)).consumeMData
    unless tys.size ≥ 2 do throwError "[specimen_fundep] {n}: needs two premises `R a…` and `R b…`"
    let p₁ := tys[tys.size - 2]!
    let p₂ := tys[tys.size - 1]!
    let some r := p₁.getAppFn.constName? | throwError "[specimen_fundep] {n}: {p₁} is not a relation applied"
    unless p₂.getAppFn.constName? == some r do
      throwError "[specimen_fundep] {n}: the last two premises apply different relations"
    let as := p₁.getAppArgs
    let bs := p₂.getAppArgs
    let eqs := eqsOf concl
    if eqs.isEmpty then throwError "[specimen_fundep] {n}: the conclusion is not an equality"
    let mut determinants := []
    let mut dependents := []
    let mut exact := []
    for i in [:as.size] do
      let a := as[i]!
      let b := bs[i]!
      let rel? := eqs.find? fun (l, r, _) => (l == a && r == b) || (l == b && r == a)
      if a == b then determinants := determinants ++ [i]
      else if let some (_, _, isEq) := rel? then
        dependents := dependents ++ [i]
        if isEq then exact := exact ++ [i]
    if dependents.isEmpty then
      throwError "[specimen_fundep] {n}: the conclusion relates no argument of the two premises"
    return { rel := r, determinants, dependents, exact }

/-- The declared dependencies of `rel`. -/
def depsOf (rel : Name) : MetaM (List Dep) := do
  let env ← getEnv
  let mut names : Array Name := (fundepAttr.ext.getState env).toList.toArray
  for i in [:env.header.moduleNames.size] do
    names := names ++ fundepAttr.ext.getModuleEntries env i
  let mut out := []
  for n in names do
    let d ← depOf n
    if d.rel == rel then out := out ++ [d]
  return out

end Specimen.Fundep
