import Specimen.Debug
import Specimen.TheoremChecker
import Specimen.LazyList
import Lean.Elab.Command

open Lean Elab Term Command Meta
open Plausible

/-! # The generated test loop

Builds the term `specimen_test` evaluates: a loop that samples the compiled checker over a
ramp of sizes, classifies each run as pass, counterexample, or discard, and on a
counterexample runs the greedy shrink descent before formatting the result.

The loop is emitted as syntax rather than run directly because the checker it calls is a
freshly elaborated definition, so it only exists in the environment being built.
-/

namespace Specimen.Tactic

/-- Build the test-loop term. `checkerIdent`, `shrinksIdent` and `diagIdent` name the three
    definitions emitted for this proposition; sizes ramp from `minSize` to `maxSize` across
    `numTests` runs. `richOutput` also enables collecting the shrink-diagnostic tree, which
    only the infoview widget consumes. Yields
    `IO.Ref (Option Specimen.TestReport) → IO Specimen.TestReport`; the reference receives the
    smallest counterexample so far while it is being shrunk.

    The draws come from one stream started at `seed` and threaded through the run by
    `Gen.runFrom`, so a run is reproducible from that number alone. `reportSeed` adds it to a
    counterexample message, which is what a run with a drawn seed needs to be repeatable; a file
    that fixes the seed already knows it, so its pinned messages stay stable. -/
def buildTestExpr (varNames : List Name) (varTypes : List Expr)
    (checkerIdent shrinksIdent diagIdent : TSyntax `term)
    (minSize maxSize numTests : Nat) (richOutput : Bool)
    (seed : Nat) (reportSeed : Bool) (basalt : Bool := false) :
    CommandElabM (TSyntax `term) := do
  -- Build per-variable labels: "  name : Type := " for the error message
  let varTypeSyntaxes ← liftTermElabM <| varTypes.mapM (fun ty => PrettyPrinter.delab ty)
  let varLabels ← liftTermElabM <| (varNames.zip varTypeSyntaxes).mapM fun (n, tySyn) => do
    let tyStr := Format.pretty (← PrettyPrinter.ppTerm tySyn)
    pure s!"  {n} : {tyStr} := "

  -- Build the formatter: for each variable, project from the tuple and repr it
  let cexIdent : TSyntax `term := mkIdent `specimen_cex
  let formatParts ← liftTermElabM <| do
    let mut parts : Array (TSyntax `term) := #[]
    for i in [:varNames.length] do
      let label := Syntax.mkStrLit varLabels[i]!
      let proj ← if varNames.length == 1 then
        pure cexIdent
      else if i == 0 then
        `(($cexIdent).1)
      else
        let mut e := cexIdent
        for _ in [:i - 1] do e ← `(($e).2)
        if i == varNames.length - 1 then
          `(($e).2)
        else
          `(($e).2.1)
      parts := parts.push (← `($label ++ reprStr $proj))
    pure parts
  let nlLit := Syntax.mkStrLit "\n"
  -- The counterexample's values, one `repr` per variable, for a caller that reads them back.
  let reprsExpr ← liftTermElabM <| do
    let mut parts : Array (TSyntax `term) := #[]
    for i in [:varNames.length] do
      let proj ← if varNames.length == 1 then pure cexIdent
        else if i == 0 then `(($cexIdent).1)
        else
          let mut e := cexIdent
          for _ in [:i - 1] do e ← `(($e).2)
          if i == varNames.length - 1 then `(($e).2) else `(($e).2.1)
      parts := parts.push (← `(reprStr $proj))
    `([$parts,*])
  let formatExpr ← liftTermElabM <|
    formatParts.toList.tail!.foldlM (fun acc part => `($acc ++ $nlLit ++ $part)) formatParts[0]!

  -- formatTuple: given tuple, repr each var on its own line
  let formatTupleIdent : TSyntax `term := mkIdent `specimen_fmt_tup
  let fmtTupleParts ← liftTermElabM <| do
    let mut parts : Array (TSyntax `term) := #[]
    for i in [:varNames.length] do
      let label := Syntax.mkStrLit s!"{varNames[i]!}="
      let proj ← if varNames.length == 1 then pure formatTupleIdent
        else if i == 0 then `(($formatTupleIdent).1)
        else
          let mut e := formatTupleIdent
          for _ in [:i - 1] do e ← `(($e).2)
          if i == varNames.length - 1 then `(($e).2) else `(($e).2.1)
      parts := parts.push (← `($label ++ reprStr $proj))
    pure parts
  let fmtTupleBody ← liftTermElabM <| match fmtTupleParts.toList with
    | [] => `("")
    | [x] => pure x
    | x :: rest => do
      let sep := Syntax.mkStrLit ", "
      rest.foldlM (fun acc part => `($acc ++ $sep ++ $part)) x

  -- The test expression now returns (String, Nat, List (String × List (String × String × String)))
  -- = (resultMessage, shrinkCount, shrinkTree)
  -- shrinkTree: for each shrink round, (tupleRepr, diagnostics)
  let minSizeLit := Syntax.mkNumLit (toString minSize)
  let maxSizeLit := Syntax.mkNumLit (toString maxSize)
  let numTestsLit := Syntax.mkNumLit (toString numTests)
  -- Denominator for the size ramp (spread min..max over the test runs; avoid div-by-zero).
  let rampDenomLit := Syntax.mkNumLit (toString (Nat.max 1 (numTests - 1)))
  -- Only collect the (expensive) shrink-diagnostic tree when the widget is enabled.
  let collectDiagLit : TSyntax `term ← liftTermElabM <| if richOutput then `(true) else `(false)
  -- Shrink controls
  let shrinkEnabled := Lean.Option.get (← getOptions) specimen.shrink
  let shrinkEnabledLit : TSyntax `term ← liftTermElabM <| if shrinkEnabled then `(true) else `(false)
  let shrinkBreadth := Lean.Option.get (← getOptions) specimen.shrinkBreadth
  let shrinkDepthLit := Syntax.mkNumLit (toString (Lean.Option.get (← getOptions) specimen.shrinkDepth))
  let traceLit : TSyntax `term ← liftTermElabM <|
    if Lean.Option.get (← getOptions) specimen.shrinkTrace then `(true) else `(false)
  let attemptsLit := Syntax.mkNumLit (toString (Lean.Option.get (← getOptions) specimen.shrinkAttempts))
  let roundLimitLit := Syntax.mkNumLit (toString (max 32 (shrinkBreadth * varNames.length * 2)))
  -- Diagnostic display cap: at most breadth candidates per variable.
  let diagCapLit := Syntax.mkNumLit (toString (shrinkBreadth * varNames.length + 1))
  -- `_root_`-qualified, because the file being elaborated has `open Plausible`, where a bare
  -- `Gen` is `Plausible.Gen` and these three names would not resolve.
  let stdGenTy : TSyntax `term := mkIdent `_root_.StdGen
  let mkStdGenFn : TSyntax `term := mkIdent `_root_.mkStdGen
  let runFromFn : TSyntax `term := mkIdent `_root_.Gen.runFrom
  let seedLit := Syntax.mkNumLit (toString seed)
  -- A drawn seed is worth printing, since it is the only way back to the run that failed.
  let seedNote := Syntax.mkStrLit (if reportSeed then s!", seed {seed}" else "")
  -- One draw of the checker, in the shape the loop classifies: the outer `Except` an abort, the
  -- inner a discard. Under Basalt the checker is a `Specimen.Sampler`, run directly on the stream; a
  -- refutation and a labelled failure are both discards, and an abort (which carries no next state)
  -- advances the stream by one draw so the run continues.
  -- The `Sampler` names are built unhygienically: this module does not import the Basalt path, so a
  -- quoted name would not resolve here; it resolves in the file running the test, which does.
  let resOk : Ident := mkIdent `_root_.Specimen.Sampler.Res.ok
  let resRefute : Ident := mkIdent `_root_.Specimen.Sampler.Res.refute
  let resFail : Ident := mkIdent `_root_.Specimen.Sampler.Res.fail
  let resAbort : Ident := mkIdent `_root_.Specimen.Sampler.Res.abort
  let stdNextFn : Ident := mkIdent `_root_.stdNext
  let drawOnce : TSyntax `term ← liftTermElabM <| if basalt then
    `(fun (sz : Nat) (specimen_g : $stdGenTy) =>
        match ($checkerIdent) sz sz sz specimen_g with
        | $resOk:ident (true, _) g => (Specimen.TestOutcome.pass, g)
        | $resOk:ident (false, a) g => (Specimen.TestOutcome.counterexample a, g)
        | $resRefute:ident g => (Specimen.TestOutcome.refuted, g)
        | $resFail:ident _ g => (Specimen.TestOutcome.exhausted, g)
        | $resAbort:ident _ => (Specimen.TestOutcome.aborted, ($stdNextFn specimen_g).2))
  else
    `(fun (sz : Nat) (specimen_g : $stdGenTy) =>
        let (r, g) := $runFromFn (($checkerIdent) sz sz sz) sz specimen_g
        (Specimen.TestOutcome.ofPlausible r, g))
  liftTermElabM <| `((fun (specimen_best : IO.Ref (Option Specimen.TestReport)) => (do
    let mut successes : Nat := 0
    let mut discards : Nat := 0
    let mut refuted : Nat := 0
    let mut exhausted : Nat := 0
    let mut aborted : Nat := 0
    -- One stream for the whole run, advanced by `Gen.runFrom` even when a draw dead-ends, so the
    -- tests explore different inputs and the run is reproducible from the seed alone.
    let mut specimen_rng : $stdGenTy := $mkStdGenFn $seedLit
    for i in List.range $numTestsLit do
      let sz := $minSizeLit + i * ($maxSizeLit - $minSizeLit) / $rampDenomLit
      -- A constrained generator that dead-ends yields `.error`, which counts as a discard.
      let (genResult, specimen_rng_next) := ($drawOnce) sz specimen_rng
      specimen_rng := specimen_rng_next
      match genResult with
      | Specimen.TestOutcome.pass => successes := successes + 1
      | Specimen.TestOutcome.counterexample specimen_cex_raw =>
        let fuel := 3 * (sz + 1)
        -- Inspect a bounded prefix of the actual candidate stream, recording every check.
        -- Candidate checks are thunked, so interleaving streams performs no hidden checks.
        let mut bestResult := specimen_cex_raw
        let mut bestCount : Nat := 0
        let mut bestPath : List _ := []
        let mut currentId := 0
        let mut attempts := 0
        let mut traceNodes : Array Specimen.ShrinkTraceNode := #[]
        let mut expandedIds : Array Nat := #[]
        if $traceLit then
          if let some root := LazyList.head? (($shrinksIdent) specimen_cex_raw fuel) then
            let values := (let $cexIdent:term := specimen_cex_raw; $reprsExpr)
            traceNodes := traceNodes.push ⟨0, none, "root", values,
              (reprStr specimen_cex_raw).length, root.assessment.get, false⟩
        if $shrinkEnabledLit then
          for _ in List.range $shrinkDepthLit do
            let remaining := $attemptsLit - attempts
            if remaining == 0 then break
            -- Checking a candidate may not terminate in useful time, so the counterexample in hand
            -- is saved first.
            specimen_best.set (some (
              let $cexIdent:term := bestResult
              let details := $formatExpr
              { message := s!"Found counter-example!\n{details}\n({successes} tests passed, {discards} discarded, {bestCount} shrinks{$seedNote})",
                shrinks := bestCount, shrinkAttempts := attempts, shrinkLimitReached := true,
                counterexample := $reprsExpr,
                passed := successes, refuted, exhausted, aborted : Specimen.TestReport }))
            expandedIds := expandedIds.push currentId
            let bound := min remaining $roundLimitLit
            let proposals := (Specimen.takeShrinkCandidates (bound + 1) (($shrinksIdent) bestResult fuel)).drop 1
            let mut next := bestResult
            let mut nextId := currentId
            for candidate in proposals do
              attempts := attempts + 1
              let assessment := candidate.assessment.get
              if $traceLit then
                let values := (let $cexIdent:term := candidate.value; $reprsExpr)
                traceNodes := traceNodes.push ⟨attempts, some currentId, candidate.change,
                  values, (reprStr candidate.value).length, assessment, false⟩
              if assessment.outcome == "counterexample" && Specimen.smallerShrink candidate.value next then
                next := candidate.value
                nextId := attempts
            if nextId == currentId then break
            bestResult := next
            currentId := nextId
            bestCount := bestCount + 1
            if $collectDiagLit then bestPath := bestPath ++ [next]
        let exploredTrace := traceNodes.toList.map fun node =>
          { node with expanded := expandedIds.contains node.id }
        let mut $cexIdent:term := bestResult
        let shrinkCount := bestCount
        -- Build the shrink diagnostic tree only when the widget is enabled
        -- (recomputing per-candidate outcomes is expensive for large values).
        let shrinkTree : List (String × List (String × String × String)) :=
          if $collectDiagLit then Id.run do
            let mut t : List (String × List (String × String × String)) := []
            let diag0 := LazyList.take $diagCapLit (($diagIdent) specimen_cex_raw fuel)
            let $formatTupleIdent:term := specimen_cex_raw
            t := [($fmtTupleBody, diag0)]
            for step in bestPath do
              let diagS := LazyList.take $diagCapLit (($diagIdent) step fuel)
              let $formatTupleIdent:term := step
              t := t ++ [($fmtTupleBody, diagS)]
            t
          else []
        let details := $formatExpr
        let msg := s!"Found counter-example!\n{details}\n({successes} tests passed, {discards} discarded, {shrinkCount} shrinks{$seedNote})"
        return { message := msg, shrinks := shrinkCount, shrinkTree, shrinkTrace := exploredTrace,
                 shrinkAttempts := attempts, shrinkLimitReached := attempts >= $attemptsLit, counterexample := $reprsExpr,
                 passed := successes, refuted, exhausted, aborted : Specimen.TestReport }
      | Specimen.TestOutcome.refuted => discards := discards + 1; refuted := refuted + 1
      | Specimen.TestOutcome.exhausted => discards := discards + 1; exhausted := exhausted + 1
      | Specimen.TestOutcome.aborted => discards := discards + 1; aborted := aborted + 1
    return { message := s!"{successes} tests passed ({discards} discarded)",
             passed := successes, refuted, exhausted, aborted : Specimen.TestReport }
    : IO Specimen.TestReport)))

end Specimen.Tactic
