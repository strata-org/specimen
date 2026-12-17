import Specimen.Debug
import Plausible.Arbitrary
import Specimen.ArbitrarySizedSuchThat
import Specimen.Enumerators
import Specimen.DecOpt
import Specimen.TSyntaxCombinators
import Batteries.Lean.Expr
import Specimen.Schedules
import Specimen.UnificationMonad
import Specimen.Idents
import Specimen.WorkerRegistry
import Specimen.ModeProperty
import Specimen.Utils

namespace MExp

open Plausible
open Idents Schedules
open Lean Parser Elab Term Command ToExpr TSyntax

-- Adapted from QuickChick source code
-- https://github.com/QuickChick/QuickChick/blob/internal-rewrite/plugin/newGenericLib.ml

/-- The sort of monad we are compiling to, i.e. one of the following:
    - An unconstrained / constrained generator (`Gen`)
    - An unconstrained / constrained enumerator (`Enumerator` / `Except GenError Enumerator`)
    - A Checker (`Except GenError Bool` monad) -/
inductive MonadSort
  | Gen
  | Enumerator
  | OptionTEnumerator
  | Checker
  /-- Under `specimen.emitBasalt`, a checker's question to an enumeration: a function of the
      continuation (`Specimen.CheckerSearch`, `Specimen.CheckerSearchAll`, `Specimen.searchWorker`). -/
  | CheckerSearch
  deriving Repr, BEq

/-- Determines whether a `MonadSort` corresponds to a monad
    for an enumerator (i.e. `Enumerator` or `OptionT Enumerator`) -/
def MonadSort.isEnumerator : MonadSort → Bool
  | .Enumerator | .OptionTEnumerator => true
  | _ => false

/-- An intermediate representation of monadic expressions that are
    used in generators/enumerators/checkers.
    - Schedules are compiled to `MExp`s, which are then compiled to Lean code
    - Note: `MExp`s make it easy to optimize generator code down the line
      (e.g. combine pattern-matches when we have disjoint patterns
    - The cool thing about `MExp` is that we can interpret it differently
      based on the `MonadSort` -/
inductive MExp : Type where
  /-- `MRet e` represents `return e` in some monad -/
  | MRet (e : MExp)

  /-- `MBind monadSort m1 vars m2` represents `m1 >>= fun vars => m2` in a particular monad,
       as determined by `monadSort` -/
  | MBind (monadSort : MonadSort) (m1 : MExp) (vars : List (Name × Option Expr)) (m2 : MExp)

  /-- N-ary function application -/
  | MApp (explicit : Explicit) (f : MExp) (args : List MExp)

  /-- N-ary constructor application -/
  | MCtr (explicit : Explicit) (c : Name) (args : List MExp)

  /-- Some constant name (e.g. refers to functions) -/
  | MConst (name : Name)

  /-- `MMatch scrutinee [(p1, e1), …, (pn, en)]` represents
       ```lean
       match scrutinee with
       | p1 => e1
       ...
       | pn => en
       ```
  -/
  | MMatch (explicit : Explicit) (scrutinee : MExp) (cases : List (Pattern × MExp))

  /-- Refers to a variable identifier -/
  | MId (name : Name)

  /-- A function abstraction, where `args` is a list of variable names,
      and `body` is an `MExp` representing the function body -/
  | MFun (args : List (Name × Option Expr)) (body : MExp)

  /-- A natural number or string literal. -/
  | MLit (l : Literal)

  /-- Signifies failure (corresponds to the term `OptionT.fail`) -/
  | MFail

  /-- Signifies running out of fuel -/
  | MOutOfFuel

  | MHole
  | MSort (lvl : Level)

  deriving Repr, Inhabited, BEq


/-- Converts a `ProducerSort` to a `MonadSort`
    representing an unconstrained producer (i.e. `Gen` or `Enumerator`) -/
def prodSortToMonadSort (prodSort : ProducerSort) : MonadSort :=
  match prodSort with
  | .Enumerator => MonadSort.Enumerator
  | .Generator => MonadSort.Gen

/-- Converts a `ProducerSort` to a `MonadSort`
    representing a *constrained* producer
    (i.e. `OptionT Gen` or `OptionT Enumerator`) -/
def prodSortToOptionTMonadSort (prodSort : ProducerSort) : MonadSort :=
  match prodSort with
  | .Enumerator => MonadSort.OptionTEnumerator
  | .Generator => MonadSort.Gen

/-- `MExp` representation of `EnumSizedSuchThat.enumSizedST`,
    where `prop` is the `Prop` constraining the value being enumerated
    and `fuel` is an `MExp` representing the fuel argument to the enumerator -/
def enumSizedST (prop : MExp) (fuel : MExp) : MExp :=
  .MApp .allExplicit (.MConst ``EnumSizedSuchThat.enumSizedST) [.MHole, prop, .MHole, fuel]

/-- `MExp` representation of `ArbitrarySizedSuchThat.arbitrarySizedST`,
    where `prop` is the `Prop` constraining the value being generated
    and `fuel` is an `MExp` representing the fuel argument to the generator -/
def arbitrarySizedST (prop : MExp) (fuel : MExp) : MExp :=
  .MApp .allExplicit (.MConst ``ArbitrarySizedSuchThat.arbitrarySizedST) [.MHole, prop, .MHole, fuel]

/-- `MExp` representation of `BacktrackGenFor.gen`, the Basalt-general counterpart of
    `arbitrarySizedST`.

    Seven more holes than `arbitrarySizedST`, and the leaf size, because the field is
    `{α} → (P) → [inst] → {G} → [Gen G] → [Fail G] → [FailWith _ G] → [Backtrack G] →
    [MonoBacktrack G] → [Pick G] → (size leafSize : Nat) → G α`, the leaf size always `initSize`:
    under `@` every binder must be supplied, so `G` gets a hole solved by unification against the
    expected type, and its instances get holes solved by instance synthesis.

    The name is unqualified so it resolves in the *emitted* code's scope rather than requiring
    Specimen's own modules to import Basalt. -/
def backtrackGenForCall (prop : MExp) (fuel : MExp) : MExp :=
  .MApp .allExplicit (.MConst (Name.mkStr2 "BacktrackGenFor" "gen"))
    [.MHole, prop, .MHole, .MHole, .MHole, .MHole, .MHole, .MHole, .MHole, .MHole, fuel, .MId `initSize]

/-- `MExp` representation of `EnumFor.enum`, the enumerator counterpart of `backtrackGenForCall`, with the
    same binders. -/
def enumForCall (prop : MExp) (fuel : MExp) : MExp :=
  .MApp .allExplicit (.MConst (Name.mkStr2 "EnumFor" "enum"))
    [.MHole, prop, .MHole, .MHole, .MHole, .MHole, .MHole, .MHole, .MHole, .MHole, fuel, .MId `initSize]

/-- `ok x` is an `MExp` representing `Except.ok x`. -/
def ok (x : MExp) : MExp :=
  .MApp .allowImplicit (.MConst ``Except.ok) [x]

/-- `okTrue` is an `MExp` representing `ok true`
    - This expression is often used when deriving checkers, so we define it here as an abbreviation. -/
def okTrue : MExp :=
  ok (.MConst ``true)

/-- `okFalse` is an `MExp` representing `ok false`
    - This expression is often used when deriving checkers, so we define it here as an abbreviation. -/
def okFalse : MExp :=
  ok (.MConst ``false)


/-- Converts a `List α` to a right-nested "tuple", where the function `pair`
    is used to create tuples. Produces `(a, (b, c))` for `[a, b, c]`. -/
def tupleOfList [Inhabited α] (pair : α → α → α) (l : List α) (default : Option α) : α :=
  match l with
  | [] => default.get!
  | [x] => x
  | x :: xs => pair x (tupleOfList pair xs default)


/-- Converts a list of `Pattern`s to a one single `Pattern` expressed
    as a tuple -/
def patternTupleOfList (xs : List Pattern) : Pattern :=
  tupleOfList (fun x y => Pattern.CtorPattern ``Prod.mk [x, y]) xs none

/-- Compiles a `Pattern` to a `TSyntax term` -/
partial def compilePattern (explicit : Explicit) (p : Pattern) : MetaM (TSyntax `term) :=
  match p with
  | .UnknownPattern u => `($(mkIdent u):ident)
  | .CtorPattern ctorName args => do
    let compiledArgs ← args.toArray.mapM <| compilePattern explicit
    match explicit with
    | .allExplicit =>
    `(@$(mkIdent ctorName):ident $compiledArgs*)
    | .allowImplicit =>
    `($(mkIdent ctorName):ident $compiledArgs*)
  | .LitPattern l => mkLiteral l


/-- Names a pattern binds. -/
partial def patternVars : Pattern → List Name
  | .UnknownPattern u => [u]
  | .CtorPattern _ args => args.flatMap patternVars
  | .LitPattern _ => []

/-- Whether `c` is the only constructor of its type. -/
private def soleCtor (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.ctorInfo ci) =>
    match env.find? ci.induct with
    | some (.inductInfo ii) => ii.ctors.length == 1
    | _ => false
  | _ => false

/-- Matches every value once variables are erased — so testing it would filter nothing, and Lean would
    reject the `| _ => false` arm after it as redundant. A name that is a constructor (`Pattern` spells
    nullary constructors as `UnknownPattern` too) is irrefutable only if it is its type's sole constructor. -/
partial def irrefutableErased (env : Environment) : Pattern → Bool
  | .UnknownPattern u => !env.isConstructor u || soleCtor env u
  -- A head that is not a constructor is a type argument (`Nat` in `@Prod.mk Nat Nat a b`), matched by
  -- every value of its position.
  | .CtorPattern c args => !env.isConstructor c || (soleCtor env c && args.all (irrefutableErased env))
  | .LitPattern _ => false

/-- `p` as a pattern term with every variable replaced by a `_` **hole**. (`mkIdent `_` would be a
    variable *named* `_`, and two of them in one pattern clash.) Constructor names are kept. -/
partial def compileErasedPattern (env : Environment) (explicit : Explicit) : Pattern → MetaM (TSyntax `term)
  | .UnknownPattern u => if env.isConstructor u then `($(mkIdent u):ident) else `(_)
  | .CtorPattern ctorName args => do
    let compiledArgs ← args.toArray.mapM (compileErasedPattern env explicit)
    match explicit with
    | .allExplicit => `(@$(mkIdent ctorName):ident $compiledArgs*)
    | .allowImplicit => `($(mkIdent ctorName):ident $compiledArgs*)
  | .LitPattern l => mkLiteral l

/-- The input test a branch's schedule starts with, as a `Bool` term — or `none` if it starts with none.

    Walks the **leading** `.Match` steps. A step whose scrutinee is not bound by an earlier leading pattern
    must be an input (nothing else is bound yet), and contributes
    `match x with | ⟨pattern, variables erased⟩ => true | _ => false`; a step on a variable an earlier
    pattern bound is skipped (it would need a nested match), as is one whose erased pattern is irrefutable.
    Skipping only weakens the guard. The result is implied by the branch's own leading matches succeeding,
    so filtering on it is sound. -/
def inputGuard? (steps : List ScheduleStep) : MetaM (Option (TSyntax `term)) := do
  let env ← getEnv
  let mut bound : List Name := []
  let mut tests : Array (TSyntax `term) := #[]
  for step in steps do
    match step with
    | .Match explicit scrutinee pattern =>
      if !bound.contains scrutinee && !irrefutableErased env pattern then
        let lhs ← compileErasedPattern env explicit pattern
        tests := tests.push (← `(match $(mkIdent scrutinee):ident with | $lhs => true | _ => false))
      bound := bound ++ patternVars pattern
    | _ => break
  if tests.isEmpty then return none
  let mut acc := tests[0]!
  for t in tests[1:] do
    acc ← `($acc && $t)
  return some acc

/-- `MExp` representation of a `DecOpt` instance (a checker).
    Specifically, `decOptChecker prop fuel` represents the term
    `DecOpt.decOpt $prop $fuel`. -/
def decOptChecker (prop : MExp) (fuel : MExp) : MExp :=
  .MApp .allExplicit (.MConst ``DecOpt.decOpt) [prop, .MHole, fuel]

/-- Converts a `ConstructorExpr` to an `MExp` -/
partial def constructorExprToMExp (exp : Explicit) (expr : ConstructorExpr) : MExp :=
  match expr with
  | .Unknown u => .MId u
  | .Hole => .MHole
  | .Ctor c args | .TyCtor c args => .MCtr exp c (constructorExprToMExp exp <$> args)
  | .FuncApp f args => .MApp exp (.MId f) (constructorExprToMExp exp <$> args)
  | .Lit l => .MLit l
  | .CSort lvl => .MSort lvl

partial def mexpToConstructorExpr (m : MExp) : Option ConstructorExpr :=
  match m with
  | .MId u => return .Unknown u
  | .MCtr _explicit c args => do
    let convertedArgs ← args.mapM mexpToConstructorExpr
    return .Ctor c convertedArgs
  | .MApp _explicit (.MId f) args => do
    let convertedArgs ← args.mapM mexpToConstructorExpr
    return .FuncApp f convertedArgs
  | .MLit l => return .Lit l
  | .MSort lvl => return .CSort lvl
  | .MHole => return .Hole
  | _ => none

/-- `MExp` representation of a recursive function call,
    where `f` is the function name, `fuelPrimeName` is the name for `fuel'`,
    `sizeExpr` is the size budget expression passed to the recursive call (an `MExp` rather
    than a bare `Name` because it may be `size' / N` when the constructor has N size-consuming
    calls — see `countSizeConsumingCalls`), and `args` are the input arguments -/
def recCall (f : Name) (fuelPrimeName : Name) (sizeExpr : MExp) (args : List ConstructorExpr) : MExp :=
  .MApp .allowImplicit (.MId f) $
    [.MId fuelPrimeName, .MId `initSize, sizeExpr] ++ (constructorExprToMExp .allExplicit <$> args)

/-- Converts a `HypothesisExpr` to an `MExp` -/
def hypothesisExprToMExp (hypExpr : HypothesisExpr) : MExp :=
  let (ctorName, ctorArgs) := hypExpr
  .MCtr .allExplicit ctorName (constructorExprToMExp .allExplicit <$> ctorArgs)

def hypothesisMExpToExpr (m : MExp) : Option Expr := do
  let .MCtr .allExplicit ctorName args := m | none
  let cargs ← args.mapM mexpToConstructorExpr
  return constructorExprToExpr ((.Ctor ctorName cargs))

/-- `Pattern` that represents a wildcard (i.e. `_` on the LHS of a pattern-match) -/
def wildCardPattern : Pattern :=
  .UnknownPattern `_

/-- `MExp` representing a pattern-match on a `scrutinee` of type `Except _ Bool`.
     Specifically, `matchOptionBool scrutinee trueBranch falseBranch` represents
     ```lean
     match scrutinee with
     | .ok true => $trueBranch
     | .ok false => $falseBranch
     | .error _ => $MExp.MOutOfFuel
     ```
-/
def matchExceptBool (scrutinee : MExp) (trueBranch : MExp) (falseBranch : MExp) : MExp :=
  .MMatch .allowImplicit scrutinee
    [
      (.CtorPattern ``Except.ok [.UnknownPattern ``true], trueBranch),
      (.CtorPattern ``Except.ok [.UnknownPattern ``false], falseBranch),
      (.CtorPattern ``Except.error [wildCardPattern], .MOutOfFuel)
    ]

/-- `CompileScheduleM` is a monad for compiling `Schedule`s to `TSyntax term`s.
    Under the hood, this is just a `State` monad stacked on top of `TermElabM`,
    where the state is an `Array` of `TSyntax term`s, representing any auxiliary typeclass
    instances that need to derived beforehand.  -/
abbrev CompileScheduleM (α : Type) := StateT (TSyntaxArray `term) TermElabM α

/-- `MExp` representation of an unconstrained producer,
    parameterized by a `producerSort` and the type `ty` (represented as a `TSyntax term`)
    of the value being generated -/
def unconstrainedProducer (prodSort : ProducerSort) (ty : TSyntax `term)
    (fuel : MExp := .MId `initSize) : CompileScheduleM MExp := do
  -- Under Basalt an unconstrained sub-producer must be polymorphic in the generator monad, so
  -- Plausible's `Arbitrary` (fixed at `Plausible.Gen`) cannot be used — it type-errors inside a
  -- Basalt-targeted body.
  --
  -- `Basalt.ArbitrarySized` rather than `Basalt.Arbitrary`: Basalt's `Gen` has no ambient size, so the
  -- size Plausible's leaves read from it is passed instead, as the leaf size `initSize`, and a derived
  -- datatype only ever has the sized form. Generators and enumerators draw through the same class.
  let useBasalt := (Lean.Option.get (← getOptions) specimen.emitBasalt)
  let typeClassName :=
    match useBasalt, prodSort with
    | true, _ => Name.mkStr2 "Basalt" "ArbitrarySized"
    | false, .Enumerator => ``Enum
    | false, .Generator => ``Arbitrary
  let typeClassInstance ← `( $(Lean.mkIdent typeClassName) $ty:term )

  -- Add the `typeClassInstance` for the unconstrained producer to the state,
  -- then obtain the `MExp` representing the unconstrained producer
  StateT.modifyGet $ fun instances =>
    let producerMExp :=
      match useBasalt, prodSort with
      | true, _ =>
        .MApp .allowImplicit (.MConst (Name.mkStr3 "Basalt" "ArbitrarySized" "arbitrarySized")) [fuel]
      | false, .Enumerator => .MConst ``Enum.enum
      | false, .Generator => .MConst ``Arbitrary.arbitrary
    (producerMExp, instances.push typeClassInstance)

mutual

  partial def delabMexpAsExpr (mexp : MExp) : CompileScheduleM (TSyntax `term) := do
    let a ← (pure <$> hypothesisMExpToExpr mexp).getD (throwError "hypothesis mexp fails to turn to expr")
    let lctx ← getLCtx
    delabExprInLocalContext lctx a

  /-- Compiles a `MExp` to a Lean `doElem`, according to the `DeriveSort` provided -/
  partial def mexpToTSyntax (mexp : MExp) (deriveSort : DeriveSort) : CompileScheduleM (TSyntax `term) :=
    match mexp with
    | .MSort _ => `(Sort _)
    | .MHole => `(_)
    | .MId v | .MConst v => `($(mkIdent v))
    | .MApp explicit func args => do
      let f ← mexpToTSyntax func deriveSort
      let compiledArgs ← args.toArray.mapM (fun e => mexpToTSyntax e deriveSort)
      match explicit with
      | .allowImplicit => `($f $compiledArgs*)
      | .allExplicit => `(@$f $compiledArgs*)
    | .MCtr explicit ctorName args => do
      let compiledArgs ← args.toArray.mapM (fun e => mexpToTSyntax e deriveSort)
      match explicit with
      | .allowImplicit => `($(mkIdent ctorName) $compiledArgs*)
      | .allExplicit => `(@$(mkIdent ctorName) $compiledArgs*)
    | .MFun vars body => do
      let compiledBody ← mexpToTSyntax body deriveSort
      match vars with
      | [] => throwError "empty list of function arguments supplied to MFun"
        -- When we have multiple args, create a tuple containing all of them
        -- in the argument of the lambda
      | _ =>  do
        let args ← mkTuple vars
        `((fun $args:term => $compiledBody))
    | .MFail | .MOutOfFuel =>
      -- Outside the Basalt path these two compile to the same term, and the distinction survives only
      -- because `Gen.outOfFuelError` carries a message that `GenError.isInconclusive` recognises.
      -- Under Basalt one is a refutation (`Fail`) and the other a labelled failure (`FailWith`).
      do
      let useBasalt := (Lean.Option.get (← getOptions) specimen.emitBasalt)
        && (deriveSort matches .Generator || deriveSort matches .Enumerator)
      if useBasalt then
        match mexp with
        | .MOutOfFuel => `($backtrackGenExhaustFn)
        | _ => `($backtrackGenRefuteFn)
      else
      match deriveSort with
      | .Generator | .Enumerator => `($failFn $genericFailure)
      | .Theorem => `(return ($(mkIdent ``Except.error) $genericFailure))
      | .Checker => `($(mkIdent ``Except.ok) $(mkIdent ``false))
    | .MRet e => do
      let e' ← mexpToTSyntax e deriveSort
      if Lean.Option.get (← getOptions) specimen.plainBinds then
        `($(mkIdent ``Pure.pure) $e')
      else
      `(return $e')
    | .MBind monadSort m vars k => do
      -- Compile the monadic expression `m` and the continuation `k` to `TSyntax term`s
      let m1 ← mexpToTSyntax m deriveSort
      let k1 ← mexpToTSyntax k deriveSort
      match deriveSort, monadSort with
      | .Generator, .Gen
      | .Theorem, .Gen
      | .Enumerator, .Enumerator
      | .Enumerator, .OptionTEnumerator =>
        -- If there are multiple variables that are bound to the result
        -- of the monadic expression `m`, convert them to a tuple
        let compiledArgs ←
          if vars.isEmpty then
            throwError m!"empty list of vars supplied to MBind, deriveSort = {repr deriveSort}, monadSort = {repr monadSort}, m1 = {m1}, k1 = {k1}"
          else
            mkTuple vars
        -- If we have a producer, we can just produce a monadic bind
        if Lean.Option.get (← getOptions) specimen.plainBinds then
          `($(mkIdent ``Bind.bind) $m1:term (fun $compiledArgs:term => $k1:term))
        else
        `(do let $compiledArgs:term ← $m1:term ; $k1:term)
      | .Generator, .Checker
      | .Enumerator, .Checker => do
        -- If a producer invokes a checker, we have to invoke the checker
        -- provided by the `DecOpt` instance for the proposition, then pattern
        -- match on its result
        let trueCase ← `(Term.matchAltExpr| | $(mkIdent ``Except.ok) $(mkIdent ``true) => $k1)
        let useBasalt := (Lean.Option.get (← getOptions) specimen.emitBasalt)
          && (deriveSort matches .Generator || deriveSort matches .Enumerator)
        -- `DecOpt` is three-valued, and the two failures mean different things: `ok false` is a
        -- definite "this constructor does not apply", `error` only says the checker ran out of budget.
        --
        -- Under `Plausible.Gen` there is nowhere to put that difference — failure is a single thrown
        -- error — so both collapse. Under Basalt they must not: a refutation is `Fail.fail` and an
        -- undecided premise `FailWith`, so an inconclusive premise stays inconclusive. Collapsing
        -- `error` into a refutation would let a *derived* checker that merely ran out of fuel be
        -- reported as a definite refutation of the whole branch, and `backtrack` would then be
        -- entitled to report a refutation for a relation that is in fact inhabited. This is the same
        -- distinction the `size = 0` case preserves with `Specimen.truncated`.
        let cases ←
          if useBasalt then do
            let falseCase ← `(Term.matchAltExpr|
              | $(mkIdent ``Except.ok) $(mkIdent ``false) => $backtrackGenRefuteFn)
            let errCase ← `(Term.matchAltExpr| | _ => $basaltInconclusiveFn)
            pure #[trueCase, falseCase, errCase]
          else do
            let wildCardCase ← `(Term.matchAltExpr| | _ => $failFn $genericFailure)
            pure #[trueCase, wildCardCase]
        `(match $m1:term with $cases:matchAlt*)
      | .Theorem, .Checker => do
        -- For theorem mode: return the error as a value rather than throwing,
        -- so the RNG state is not reset on discard
        let trueCase ← `(Term.matchAltExpr| | $(mkIdent ``Except.ok) $(mkIdent ``true) => $k1)
        let wildCardCase ← `(Term.matchAltExpr| | _ => return ($(mkIdent ``Except.error) $genericFailure))
        let cases := #[trueCase, wildCardCase]
        `(match $m1:term with $cases:matchAlt*)
      | .Checker, .Checker =>
        -- If the continuation of the bind is just returning `some True`,
        -- we can just inline the checker call `m1` to avoid the extra indirection
        -- of calling checker combinator functions
        if k == okTrue then
          `($m1:term)
        else
          -- For checkers, we can just invoke `DecOpt.andOptList`
          `($andOptListFn [$m1:term, $k1:term])
      | .Checker, .CheckerSearch => do
          let args ←
            if vars.isEmpty then
              throwError m!"empty list of vars supplied to MBind, deriveSort = {repr deriveSort}, monadSort = {repr monadSort}, m1 = {m1}, k1 = {k1}"
            else
              mkTuple vars
          `($m1:term (fun $args:term => $k1:term))
      | .Checker, .Enumerator
      | .Checker, .OptionTEnumerator => do
          -- If there are multiple variables that are bound to the result
          -- of the enumerator `m`, convert them to a tuple
          let args ←
            if vars.isEmpty then
              throwError m!"empty list of vars supplied to MBind, deriveSort = {repr deriveSort}, monadSort = {repr monadSort}, m1 = {m1}, k1 = {k1}"
            else
              mkTuple vars
          let fuelForEnumerator ← `($initSizeIdent:term)
          match monadSort with
          | .Enumerator =>
            -- If a checker invokes an unconstrained enumerator,
            -- we call `EnumeratorCombinators.enumerating` a la QuickChick
            `($enumeratingFn $m1:term (fun $args:term => $k1:term) $fuelForEnumerator:term)
          | .OptionTEnumerator =>
            -- If a checker invokes a contrained enumerator,
            -- we call `EnumeratorCombinators.enumeratingOpt` a la QuickChick
            `($enumeratingOptFn $m1:term (fun $args:term => $k1:term) $fuelForEnumerator:term)
          | .(_) => throwError "Unreachable pattern match: Checkers can only invoke enumerators in this branch"
      | _, _ => throwError m!"Invalid monadic bind for deriveSort {repr deriveSort}"
    | .MMatch explicit scrutinee cases => do
      -- Compile the scrutinee, the LHS & RHS of each case separately
      let compiledScrutinee ← mexpToTSyntax scrutinee deriveSort
      let compiledCases ← cases.toArray.mapM (fun (pattern, rhs) => do
        let lhs ← compilePattern explicit pattern
        let compiledRHS ← mexpToTSyntax rhs deriveSort
        `(Term.matchAltExpr| | $lhs:term => $compiledRHS))
      `(match $compiledScrutinee:term with $compiledCases:matchAlt*)
    | .MLit l => mkLiteral l

  /-- `MExp` representation of a constrained producer,
      parameterized by a `producerSort`, a list of variable names & their types `varsTys`,
      and a `Prop` (`prop`) constraining the values being produced

      - Note: this function corresponds to `such_that_producer`
        in the QuickChick code -/
  partial def constrainedProducer (prodSort : ProducerSort) (varsTys : List (Name × Option ConstructorExpr)) (prop : MExp) (fuel : MExp) : CompileScheduleM MExp :=
    if varsTys.isEmpty then
      panic! "Received empty list of variables for constrainedProducer"
    else do
      -- Determine whether the typeclass instance for the constrained generator already exists
      -- i.e. check if an instance for `ArbitrarySizedSuchThat` / `EnumSizedSuchThat` with the
      -- specified `argTys` and `prop` already exists
      let (args, argTys) := List.unzip varsTys
      let argTyExprs := argTys.map (Option.map ToExpr.toExpr)
      let typedArgs := List.zip args argTyExprs
      let argsTuple ← mkTuple typedArgs
      let propBody ← delabMexpAsExpr prop
      -- Under Basalt a constrained sub-producer is looked up through `BacktrackGenFor` (`EnumFor`)
      -- rather than `ArbitrarySizedSuchThat` (`EnumSizedSuchThat`), both for the recorded instance
      -- constraint and for the call.
      let useBasalt := (Lean.Option.get (← getOptions) specimen.emitBasalt)
      let typeClassName :=
        match useBasalt, prodSort with
        | true, .Generator => Name.mkStr1 "BacktrackGenFor"
        | true, .Enumerator => Name.mkStr1 "EnumFor"
        | false, .Enumerator => ``EnumSizedSuchThat
        | false, .Generator => ``ArbitrarySizedSuchThat
      let typeClassInstance ← `($(mkIdent typeClassName) `_ (fun $argsTuple:term => $propBody))

      -- Add the `typeClassInstance` for the constrained producer to the state,
      -- then obtain the `MExp` representing the constrained producer
      StateT.modifyGet $ fun instances =>
        let producerWithArgs := MExp.MFun typedArgs prop
        let producerMExp :=
          match useBasalt, prodSort with
          | true, .Generator => backtrackGenForCall producerWithArgs fuel
          | true, .Enumerator => enumForCall producerWithArgs fuel
          | false, .Enumerator => enumSizedST producerWithArgs fuel
          | false, .Generator => arbitrarySizedST producerWithArgs fuel
        (producerMExp, instances.push typeClassInstance)

end

/-- Under `specimen.preferTotal`, whether the premise `hyp`, searched for its argument `v`, has a
    total producer (`TotalFor`). A generator then draws `v` from it. -/
def totalPremise (v : Name) (hyp : HypothesisExpr) : TermElabM Bool := do
  unless Lean.Option.get (← getOptions) specimen.preferTotal do return false
  unless Lean.Option.get (← getOptions) specimen.emitTotal do return false
  Specimen.hasTotalDraw [v] hyp

/-- Under `specimen.preferTotal`, whether the check `hyp` has a derived total checker (`Decidable`). It is then
    called directly, with no fuel and no size: `DecOpt.decOpt` at `instDecOptOfDecidable`, which runs the
    total worker `W.dec`. -/
def totalCheck (hyp : HypothesisExpr) : TermElabM Bool := do
  unless Lean.Option.get (← getOptions) specimen.preferTotal do return false
  unless Lean.Option.get (← getOptions) specimen.emitTotal do return false
  -- a derived total worker's relation: a premise that merely has a `Decidable` instance (`a ≤ b`, a
  -- hand-written checker's) keeps the check it had
  unless (Specimen.totalWorkers (← getEnv)).any fun (_, i) => i.sort == .Checker && i.rel == hyp.1 do
    return false
  Specimen.hasTotalInstanceAt { inductiveName := hyp.1, outputIndices := [], deriveSort := .Checker } hyp.2

/-- Under `specimen.preferTotal`, for a premise `hyp` searched for several arguments `vs`: if it has a
    total producer of their tuple, returns the variables in argument order, the tuple's type, and
    `hyp` with each variable replaced by its projection out of the tuple variable `p`. -/
def totalPremiseMulti (vs : List (Name × Option ConstructorExpr)) (hyp : HypothesisExpr) (p : Name) :
    TermElabM (Option (List (Name × Option ConstructorExpr) × ConstructorExpr × HypothesisExpr)) := do
  unless Lean.Option.get (← getOptions) specimen.preferTotal do return none
  unless Lean.Option.get (← getOptions) specimen.emitTotal do return none
  -- (the positions, and the instance, as the scoring of the schedule asked: `Specimen.hasTotalDraw`)
  unless ← Specimen.hasTotalDraw (vs.map (·.1)) hyp do return none
  let some is := Specimen.totalDrawIndices (vs.map (·.1)) hyp | return none
  -- and each variable's type, which the tuple's type is built from
  let mut pos : List (Nat × Name × ConstructorExpr) := []
  for ((v, ty?), i) in vs.zip is do
    let some ty := ty? | return none
    pos := pos ++ [(i, v, ty)]
  pos := pos.mergeSort fun a b => a.1 ≤ b.1
  let n := pos.length
  -- The `k`th of the `n` components of the right-nested tuple `p`.
  let proj (k : Nat) : ConstructorExpr := Id.run do
    let mut e : ConstructorExpr := .Unknown p
    for _ in [:k] do e := .FuncApp ``Prod.snd [.Hole, .Hole, e]
    if n > 1 && k < n - 1 then e := .FuncApp ``Prod.fst [.Hole, .Hole, e]
    return e
  let args := hyp.2.map fun a => match a with
    | .Unknown u => match pos.findIdx? (·.2.1 == u) with
      | some k => proj k
      | none => a
    | _ => a
  let tys := pos.map (·.2.2)
  let tupleTy := tys.dropLast.foldr (fun t acc => .TyCtor ``Prod [t, acc]) tys.getLast!
  return some (pos.map fun (_, v, t) => (v, some t), tupleTy, (hyp.1, args))

private def nameAndConstructorExprToTypedVar (v : Name × Option ConstructorExpr) : Name × Option Expr :=
  Prod.map id (ToExpr.toExpr <$> ·) v

/-- `TotalFor.run` on the predicate `fun x => hyp`. -/
private def totalRun (x : Name) (ty : Option Expr) (hyp : HypothesisExpr) : MExp :=
  .MApp .allExplicit (.MConst ``Specimen.TotalFor.run)
    [.MHole, .MFun [(x, ty)] (hypothesisExprToMExp hyp), .MHole, .MHole, .MHole, .MHole, .MHole]

/-- Under `specimen.preferTotal`, a generator's search of `hyp` for `varsTys` drawn from the premise's
    total producer, run directly (no size) as a sub-generator. Returns the producer and the variables
    it binds, or `none` if the premise has no total producer. -/
private def totalPremiseProducer? (varsTys : List (Name × Option ConstructorExpr)) (hyp : HypothesisExpr) :
    TermElabM (Option (MExp × List (Name × Option Expr))) := do
  match varsTys with
  | [] => return none
  | [(v, ty)] =>
    unless ← totalPremise v hyp do return none
    return some (totalRun v (ty.map ToExpr.toExpr) hyp, varsTys.map nameAndConstructorExprToTypedVar)
  | _ =>
    let p := Name.mkSimple "p_total"
    let some (vs', tupleTy, hyp') ← totalPremiseMulti varsTys hyp p | return none
    return some (totalRun p (some (ToExpr.toExpr tupleTy)) hyp', vs'.map nameAndConstructorExprToTypedVar)

/-- A step of a schedule that is called through a total program, as `scheduleStepToMExp` compiles it, with
    no size: a generator's draw of `targetInductive` (in another mode) from its total producer
    (`TotalFor.run`), and a check by a derived total checker, of whatever relation, in a generator, an
    enumerator or a checker (`totalCheck`: `DecOpt.decOpt` at `instDecOptOfDecidable`, no fuel). -/
def totalCallStep (targetInductive : Name) : ScheduleStep → TermElabM Bool
  | .SuchThat vs (.NonRec hyp) ps => do
    unless Lean.Option.get (← getOptions) specimen.emitBasalt do return false
    unless ps matches .Generator do return false
    unless hyp.1 == targetInductive do return false
    return (← totalPremiseProducer? vs hyp).isSome
  -- a check by a derived total checker, called directly with no fuel and no size, in a generator, an
  -- enumerator or a checker, of whatever relation (`totalCheck`)
  | .Check (.NonRec hyp) _ => totalCheck hyp
  | _ => return false

/-- `specimen.sizeFreeTotals`: `totalCallStep`, so that a rule whose only calls to its relation are
    such steps is a base rule. -/
def sizeFreeStep (targetInductive : Name) (step : ScheduleStep) : TermElabM Bool := do
  unless Lean.Option.get (← getOptions) specimen.sizeFreeTotals do return false
  totalCallStep targetInductive step

/-- Whether a step consumes the size: a (mutually) recursive call, or a call to `targetInductive` in
    another mode that is not size-free (`sizeFreeStep`). -/
def stepConsumesSize (targetInductive : Name) (step : ScheduleStep) : TermElabM Bool := do
  let src? : Option Source := match step with
    | .Unconstrained _ src _ | .SuchThat _ src _ | .Check src _ => some src
    | _ => none
  match src? with
  | some (.Rec ..) | some (.MutRec ..) => return true
  | some (.NonRec (rel, _)) => return rel == targetInductive && !(← sizeFreeStep targetInductive step)
  | none => return false

/-- Compiles a `ScheduleStep` to an `MExp`.
     Note that `MExp` that is returned by this function is represented
     as a function `MExp → MExp`, akin to difference lists in Haskell
     (see https://www.seas.upenn.edu/~cis5520/22fa/lectures/stub/03-trees/DList.html)

    The arguments to this function are:
    - The current step of the schedule (`step`)
    - The function parameter `k` represents the remainder of the `mexp`
      (the rest of the monadic `do`-block)
    - `mfuel` and `defFuel` are `MExp`s representing the current size and the initial size
      supplied to the generator/enumerator/checker we're deriving
-/

def scheduleStepToMExp (step : ScheduleStep) (defFuel : MExp) (k : MExp) (outputType : Expr) (fuelPrimeName : Name) (sizeExpr : MExp) (targetInductive : Name)
    (basaltWorkers : Bool := false) : CompileScheduleM MExp :=
  match step with
  | .Unconstrained v src prodSort => do
    let monadSort := prodSortToMonadSort prodSort
    match src with
    | Source.NonRec hyp => do
      let ty ← hypothesisExprToTSyntaxTerm hyp
      let tyExpr := ToExpr.toExpr hyp
      let producer ← unconstrainedProducer prodSort ty defFuel
      if basaltWorkers && prodSort matches .Enumerator then
        let search := .MApp .allExplicit (.MConst (Name.mkStr3 "Specimen" "CheckerSearchAll" "search"))
          [hypothesisExprToMExp hyp, .MHole, defFuel]
        return .MBind .CheckerSearch search [⟨v,tyExpr⟩] k
      pure $ .MBind monadSort producer [⟨v,tyExpr⟩] k
    | Source.Rec f args | Source.MutRec f args =>
      pure $ .MBind monadSort (recCall f fuelPrimeName sizeExpr args) [⟨v, outputType⟩] k

  | .SuchThat varsTys prod ps => do
    let monadSort := prodSortToOptionTMonadSort ps
    let typedVars := List.map (nameAndConstructorExprToTypedVar) varsTys
    match prod with
    | Source.NonRec hypExpr => do
      -- Same-inductive deps share the split budget: since fuel (not size) guarantees
      -- termination, we can split size flexibly, and calls that construct the target
      -- output (even non-recursively, e.g. a different mode of the same relation)
      -- should share the budget rather than getting the full allocation meant for
      -- independent dependencies.
      let fuel := if hypExpr.1 == targetInductive then sizeExpr else defFuel
      if Lean.Option.get (← getOptions) specimen.emitBasalt && ps matches .Generator then
        if let some (producer, vars) ← totalPremiseProducer? varsTys hypExpr then
          return .MBind monadSort producer vars k
      let producer ← constrainedProducer ps varsTys (hypothesisExprToMExp hypExpr) fuel
      if basaltWorkers && ps matches .Enumerator then
        let (args, argTys) := List.unzip varsTys
        let typedArgs := List.zip args (argTys.map (Option.map ToExpr.toExpr))
        let search := .MApp .allExplicit (.MConst (Name.mkStr3 "Specimen" "CheckerSearch" "search"))
          [.MHole, .MFun typedArgs (hypothesisExprToMExp hypExpr), .MHole, fuel, defFuel]
        return .MBind .CheckerSearch search typedVars k
      pure $ .MBind monadSort producer typedVars k
    | Source.Rec f args | Source.MutRec f args =>
      let call := recCall f fuelPrimeName sizeExpr args
      -- A checker calling an enumerator of its own block reaches the worker directly rather than
      -- through `CheckerSearch`; under Basalt the worker is polymorphic in its monad, so it is run as a
      -- search rather than instantiated at the checker's.
      if basaltWorkers && ps matches .Enumerator then
        let search := .MApp .allowImplicit (.MConst (Name.mkStr2 "Specimen" "searchWorker")) [call]
        return .MBind .CheckerSearch search typedVars k
      pure $ .MBind monadSort call typedVars k
  | .Check src polarity => do
    let total ← monadLift (totalCallStep targetInductive step : TermElabM Bool)
    let checker :=
      match src with
      | Source.NonRec hypExpr =>
        -- Same-inductive deps share the split budget: since fuel (not size) guarantees
      -- termination, we can split size flexibly, and calls that construct the target
      -- output (even non-recursively, e.g. a different mode of the same relation)
      -- should share the budget rather than getting the full allocation meant for
      -- independent dependencies.
        let fuel := if hypExpr.1 == targetInductive then sizeExpr else defFuel
        -- A total checker is called directly: its verdict needs no fuel, and the size is not spent.
        if total then
          .MApp .allExplicit (.MConst ``DecOpt.decOpt)
            [hypothesisExprToMExp hypExpr, .MApp .allowImplicit (.MConst ``instDecOptOfDecidable) [], .MLit (.natVal 0)]
        else decOptChecker (hypothesisExprToMExp hypExpr) fuel
      | Source.Rec f args | Source.MutRec f args =>
        recCall f fuelPrimeName sizeExpr args

    let checker :=
      if polarity then checker
      else .MApp .allowImplicit (.MConst ``DecOpt.negOpt) [checker]

    pure $ .MBind .Checker checker [] k
  | .Match explicit scrutinee pattern => do
    -- A pattern that matches every value (only sole constructors, as in a one-constructor structure)
    -- gets no failure arm: Lean rejects `| _ => …` after it as redundant.
    if irrefutableErased (← getEnv) pattern then
      pure $ .MMatch explicit (.MId scrutinee) [(pattern, k)]
    else
      pure $ .MMatch explicit (.MId scrutinee) [(pattern, k), (wildCardPattern, .MFail)]

/-- The steps of a recursive constructor's schedule that decide whether its conclusion applies to the
    inputs: its leading input matches, and the checks on inputs alone that follow them (a non-linear
    conclusion's equalities among them). -/
def conclusionSteps (steps : List ScheduleStep) : List ScheduleStep :=
  steps.takeWhile fun
    | .Match .. => true
    | .Check (.NonRec _) _ => true
    | _ => false

/-- The `size = 0` stand-in for a recursive constructor: its conclusion is matched against the inputs
    (`conclusionSteps`), and where it matches the constructor is cut off with `Specimen.truncated`
    rather than refuted, since it would apply at a larger size. Where it does not match, the match
    fails and refutes, so a disjunction none of whose recursive constructors could apply is still
    refuted. Nothing after the conclusion is run, so no size is spent. -/
def truncationToMExp (steps : List ScheduleStep) (defFuel : MExp) (recType : Expr)
    (fuelPrimeName : Name := `fuel') (targetInductive : Name := `_unknown) : CompileScheduleM MExp :=
  List.foldrM (fun step acc => scheduleStepToMExp step defFuel acc recType fuelPrimeName
      (.MLit (.natVal 0)) targetInductive)
    (.MConst (Name.mkStr2 "Specimen" "truncated")) (conclusionSteps steps)




/-- Converts a `Schedule` (a list of `ScheduleStep`s along with a `ScheduleSort`,
    which acts as the conclusion of the schedule) to an `MExp`.
    - `mfuel` and `defFuel` are auxiliary `MExp`s representing the fuel
      for the function we are deriving (these correspond to `size` and `initSize`
      in the QuickChick code for the derived functions)
    - `targetInductive` is the inductive we're generating for (used to detect same-type deps) -/
def scheduleToMExp (schedule : Schedule) (mfuel : MExp) (defFuel : MExp) (recType : Expr) (fuelPrimeName : Name := `fuel') (sizePrimeName : Name := `size') (targetInductive : Name := `_unknown) : CompileScheduleM MExp := do
  let (scheduleSteps, scheduleSort) := schedule
  -- Compute the size expression: split budget across all size-consuming calls
  -- (self-recursive, mutual, and non-recursive calls to the same inductive)
  -- Calls through total producers (`TotalFor.run`) take no size, so they get no part of the split.
  let freeFlags ← scheduleSteps.mapM fun st => (monadLift (totalCallStep targetInductive st) : CompileScheduleM Bool)
  let consumingFlags := (scheduleSteps.zip freeFlags).map fun (st, free) =>
    !free && Schedules.countSizeConsumingCalls targetInductive [st] == 1
  let numSizeCalls := consumingFlags.count true
  let sizeExpr : MExp :=
    if numSizeCalls ≤ 1 then .MId sizePrimeName
    else .MApp .allExplicit (.MConst ``Nat.div) [.MId sizePrimeName, .MLit (.natVal numSizeCalls)]
  -- Under a budget, a generator's size-consuming calls each take their part of a drawn split.
  let budget := numSizeCalls ≥ 2 && Lean.Option.get (← getOptions) specimen.emitBasalt &&
    Lean.Option.get (← getOptions) specimen.sizeSplit &&
    scheduleSort matches .ProducerSchedule .Generator _
  let partsName := `__sizes
  let sizedSteps := (scheduleSteps.zip consumingFlags).filter (·.2) |>.map (·.1)
  let stepSizes : List MExp := Id.run do
    let mut i := 0
    let mut out := #[]
    for (_, consuming, free) in scheduleSteps.zip (consumingFlags.zip freeFlags) do
      if budget && consuming then
        out := out.push (.MApp .allExplicit (.MConst (Name.mkStr3 "Specimen" "SizeSplit" "sizeAt"))
          [.MId partsName, .MLit (.natVal i)])
        i := i + 1
      else if free then out := out.push (.MLit (.natVal 0))
      else out := out.push sizeExpr
    return out.toList
  -- Determine the *epilogue* of the schedule (i.e. what happens after we
  -- have finished executing all the `scheduleStep`s)
  let epilogue :=
    match scheduleSort with
    | .ProducerSchedule _ conclusionOutputs =>
      -- Convert all the outputs in the conclusion to `mexp`s
      let conclusionMExps := constructorExprToMExp .allowImplicit <$> conclusionOutputs
      -- If there are multiple outputs, wrap them in a tuple
      match conclusionMExps with
      | [] => panic! "No outputs being returned in producer schedule"
      | [output] => MExp.MRet output
      | outputs => MExp.MRet (tupleOfList (fun e1 e2 => .MApp .allowImplicit (.MConst ``Prod.mk) [e1, e2]) outputs outputs[0]?)
    | .CheckerSchedule => okTrue
    | .TheoremSchedule conclusion typeClassUsed =>
      -- Create a pattern-match on the result of the checker
      -- on the conclusion, returning `.ok true` or `.ok false` accordingly.
      -- Use MRet to wrap in the Gen monad (since the theorem body is monadic).
      let conclusionMExp := hypothesisExprToMExp conclusion
      let scrutinee :=
        if typeClassUsed then decOptChecker conclusionMExp mfuel
        else conclusionMExp
      matchExceptBool scrutinee (.MRet okTrue) (.MRet okFalse)
  -- Fold over the `scheduleSteps` and convert each of them to a functional `MExp`
  -- Note that the fold composes the `MExp`, and we use `foldr` since
  -- we want the `epilogue` to be the base-case of the fold
  let basalt := Lean.Option.get (← getOptions) specimen.emitBasalt
  -- Each call's floor, where the relation has a floor function (`specimen.splitFloors`): the function
  -- at the call's inputs, which the steps before the split have fixed.
  let floorFn? : Option Name := ((Lean.Option.get (← getOptions) specimen.splitFloors).splitOn ",").findSome? fun e =>
    match e.splitOn ":" with
    | [r, f] => if r.trimAscii.toString == targetInductive.toString then some f.trimAscii.toString.toName
                else none
    | _ => none
  -- Or the derived floor of the worker called (`specimen.deriveFloors`), where it was derived.
  let derived := Lean.Option.get (← getOptions) specimen.deriveFloors
  let env ← getEnv
  let ns ← getCurrNamespace
  let hasFloor (f : Name) : Bool := env.contains (f ++ `floor) || env.contains (ns ++ f ++ `floor)
  -- A floor can only read what is in scope when the split is drawn: not what a later step binds.
  let firstSized := consumingFlags.findIdx? id
  let boundBy : ScheduleStep → List Name := fun
    | .Match _ _ p => patternVars p
    | .Unconstrained v _ _ => [v]
    | .SuchThat vs _ _ => vs.map (·.1)
    | _ => []
  let boundLater : List Name := match firstSized with
    | some i => (scheduleSteps.drop i).flatMap boundBy
    | none => []
  let inScope (args : List ConstructorExpr) : Bool :=
    args.all fun a => (Schedules.varsInConstructorExpr a).all (!boundLater.contains ·)
  let callFloor : ScheduleStep → MExp := fun step =>
    match floorFn?, step with
    | some fn, .Unconstrained _ (.Rec _ args) _ | some fn, .SuchThat _ (.Rec _ args) _ =>
      if inScope args then .MApp .allExplicit (.MConst fn) (args.map (constructorExprToMExp .allExplicit))
      else .MLit (.natVal 0)
    | none, .Unconstrained _ (.Rec f args) _ | none, .SuchThat _ (.Rec f args) _
    | none, .Unconstrained _ (.MutRec f args) _ | none, .SuchThat _ (.MutRec f args) _ =>
      -- at the positions the floor reads (`floorArgs`), the others irrelevant to it
      let fl := if env.contains (f ++ `floor) then f else ns ++ f
      let args := match Specimen.floorArgPositions env fl with
        | some ps => ps.filterMap fun j => args[j]?
        | none => args
      if derived && hasFloor f && inScope args then
        .MApp .allExplicit (.MConst (f ++ `floor)) (args.map (constructorExprToMExp .allExplicit))
      else .MLit (.natVal 0)
    | _, _ => .MLit (.natVal 0)
  let uniformFloor := Lean.Option.get (← getOptions) specimen.splitFloor
  let anyFloor := floorFn?.isSome || (derived && sizedSteps.any fun st =>
    match st with
    | .Unconstrained _ (.Rec f _) _ | .SuchThat _ (.Rec f _) _
    | .Unconstrained _ (.MutRec f _) _ | .SuchThat _ (.MutRec f _) _ => hasFloor f
    | _ => false)
  let split : MExp :=
    if anyFloor then
      let floors := sizedSteps.map callFloor
      let lst := floors.foldr (fun x acc => .MApp .allowImplicit (.MConst ``List.cons) [x, acc])
        (.MConst ``List.nil)
      .MApp .allowImplicit (.MConst (Name.mkStr3 "Specimen" "SizeSplit" "draw")) [lst, .MId sizePrimeName]
    else
      .MApp .allowImplicit (.MConst (Name.mkStr3 "Specimen" "SizeSplit" "drawEven"))
        [.MLit (.natVal numSizeCalls), .MLit (.natVal uniformFloor), .MId sizePrimeName]
  -- The split is drawn just before the first call it sizes, once the steps before it have fixed what
  -- the floors read.
  let steps (basaltWorkers : Bool) := do
    List.foldrM (fun ((step, sz), i) acc => do
      let m ← scheduleStepToMExp step defFuel acc recType fuelPrimeName sz targetInductive basaltWorkers
      if budget && firstSized == some i then
        return .MBind .Gen split [⟨partsName, some (mkApp (mkConst ``List [0]) (mkConst ``Nat))⟩] m
      return m) epilogue (scheduleSteps.zip stepSizes).zipIdx
  -- A checker stays on `DecOpt` and reads its premises' enumerators through Specimen's own classes,
  -- which `Specimen.BasaltBridge` serves from the Basalt ones; only its calls into its own block's
  -- enumerators, which are Basalt workers, need adapting.
  match scheduleSort with
  | .CheckerSchedule => withOptions (·.setBool `specimen.emitBasalt false) (steps basalt)
  | _ => steps false
