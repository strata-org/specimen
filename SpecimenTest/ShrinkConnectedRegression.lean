import Specimen
import Specimen.Basalt
namespace ShrinkConnectedRegression
set_option specimen.emitBasalt true
set_option specimen.richOutput false
set_option specimen.shrinkTrace true
set_option specimen.testSeed 20261202
inductive T1 : Type where
  | c1 : T1
  | c2 : T1
  | c3 : T1

inductive T2 : Type where
  | c4 : T2
  | c5 : T2
  | c6 : T2
  | c7 : T2 → T2 → T2
  | c8 : T2 → T2
  | c9 : T2 → T2 → T2
  | c10 : T2 → T2

def f1 : T1 → T1 → T1
  | .c1, y => y
  | .c2, .c1 => .c2
  | .c2, .c2 => .c3
  | .c2, .c3 => .c1
  | .c3, .c1 => .c3
  | .c3, .c2 => .c1
  | .c3, .c3 => .c2

def f2 : T1 → T1
  | .c1 => .c1
  | .c2 => .c3
  | .c3 => .c2

def f3 : T1 → T1
  | .c1 => .c1
  | .c2 => .c2
  | .c3 => .c2

def f4 : T1 → T1 → T1 → T1
  | .c1, x, _ => x
  | .c2, _, y => y
  | .c3, _, y => y

def f5 : T2 → T1 → T1
  | .c4, s => s
  | .c5, s => f1 .c2 s
  | .c6, s => f3 s
  | .c7 a b, s => f5 b (f5 a s)
  | .c8 a, s => f2 (f5 a (f2 s))
  | .c9 a b, s => f4 s (f5 a s) (f5 b s)
  | .c10 a, s => f4 (f5 a s) (f5 a (f5 a s)) (f5 a s)

inductive R1 : T2 → T1 → Prop where
  | c11 : R1 .c4 .c1
  | c12 : R1 .c5 .c2
  | c13 : ∀ x y a b, R1 x a → R1 y b → R1 (.c7 x y) (f1 a b)
  | c14 : ∀ x a, R1 x a → R1 (.c8 x) (f2 a)
  | c15 : ∀ x y a, R1 x a → R1 y a → R1 (.c9 x y) a
  | c16 : ∀ x y a b, R1 x a → R1 y b →
      R1 (.c9 (.c7 x (.c9 y (.c8 (.c8 y)))) (.c7 (.c8 x) (.c8 x))) (f1 a b)
  | c17 : ∀ x, R1 x .c1 → R1 (.c10 x) .c1

inductive R2 : T2 → T2 → Prop where
  | c18 : ∀ x y a b, R1 x a → R1 y b → R2 (.c7 x y) (.c7 y x)
  | c19 : ∀ x y z, R2 (.c7 (.c7 x y) z) (.c7 x (.c7 y z))
  | c20 : ∀ x y, R2 (.c8 (.c7 x y)) (.c7 (.c8 x) (.c8 y))
  | c21 : ∀ x, R2 (.c8 (.c8 x)) x
  | c22 : ∀ x x' y, R2 x x' → R2 (.c7 x y) (.c7 x' y)
  | c23 : ∀ x y y', R2 y y' → R2 (.c7 x y) (.c7 x y')
  | c24 : ∀ x x', R2 x x' → R2 (.c8 x) (.c8 x')
  | c25 : ∀ x x' y, R2 x x' → R2 (.c9 x y) (.c9 x' y)
  | c26 : ∀ x y y', R2 y y' → R2 (.c9 x y) (.c9 x y')
  | c27 : ∀ x x', R2 x x' → R2 (.c10 x) (.c10 x')


open Lean Elab Command
syntax (name := assertConnectedShrink) "assert_connected_shrink" : command
@[command_elab assertConnectedShrink] unsafe def elabAssertConnectedShrink : CommandElab := fun _ => do
  let cfg ← `(Specimen.Tactic.sizeConfig| (min := 1, max := 8, tests := 100))
  let prop ← ofExcept (Parser.runParserCategory (← getEnv) `term
    "∀ (x y z : T2) (s : T1), R2 x y → R2 y z → f5 x s = f5 z s")
  let r ← Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  unless r.report.shrinks > 0 do throwError "The connected chain did not shrink"
  unless r.report.shrinkTrace.any (fun n => n.change.startsWith "aligned:" && n.assessment.outcome == "counterexample") do
    throwError "No coordinated counterexample shrink was recorded"
  unless r.report.shrinkTrace.any (fun n => n.assessment.outcome == "pass") do
    throwError "The passing boundary cases were omitted"
  unless r.report.shrinkTrace.length == r.report.shrinkAttempts + 1 do
    throwError "Candidate checks are missing from the trace"
assert_connected_shrink
end ShrinkConnectedRegression
