import Specimen
import Specimen.Basalt

/-! Shrinking that runs away must not lose the counterexample. Here checking a candidate searches the
reflexive-transitive closure `R5` of a relation that commutes and reassociates, which does not finish. -/

namespace ShrinkTimeoutTest

inductive T1 : Type where
  | c1 : T1
  | c2 : T1
  | c3 : T1
  | c4 : T1

inductive T2 : Type where
  | c5 : T1 → T2
  | c6 : T2 → T2 → T2
  | c7 : T2 → T2

def f1 : T1 → T1 → T1
  | .c4, _ => .c4
  | _, .c4 => .c4
  | .c1, y => y
  | x, .c1 => x
  | .c2, .c2 => .c3
  | .c2, .c3 => .c1
  | .c3, .c2 => .c1
  | .c3, .c3 => .c2

def f2 : T1 → T1
  | .c1 => .c1
  | .c2 => .c3
  | .c3 => .c2
  | .c4 => .c4

def f3 : T2 → T1
  | .c5 x => x
  | .c6 a b => f1 (f3 a) (f3 b)
  | .c7 a => f2 (f3 a)

inductive R1 : T2 → T2 → Prop where
  | c8 : ∀ x, R1 (.c5 x) (.c5 x)
  | c9 : ∀ b, R1 (.c5 .c4) b
  | c10 : ∀ a b c d, R1 a c → R1 b d → R1 (.c6 a b) (.c6 d c)
  | c11 : ∀ x, R1 (.c7 (.c5 x)) (.c7 (.c5 x))
  | c30 : ∀ a b, R1 a b → R1 (.c7 (.c7 a)) (.c7 (.c7 b))
  | c31 : ∀ a b c d, R1 b a → R1 d c → R1 (.c7 (.c6 a c)) (.c7 (.c6 b d))

inductive R2 : T2 → Prop where
  | c12 : R2 (.c5 .c1)
  | c13 : R2 (.c5 .c2)
  | c14 : R2 (.c5 .c3)
  | c15 : ∀ a b, R2 a → R2 b → R2 (.c6 a b)
  | c16 : ∀ a, R2 a → R2 (.c7 a)

inductive R3 : T2 → Prop where
  | c17 : R3 (.c5 .c1)
  | c18 : ∀ a b, R3 a → R3 b → R3 (.c6 a b)
  | c19 : ∀ a, R3 a → R3 (.c7 a)
  | c20 : ∀ a b, R2 a → R1 a b → R3 (.c6 a (.c7 b))
  | c21 : ∀ a b c, R2 a → R1 a b → R1 a c → R3 (.c6 a (.c6 b c))

inductive R4 : T2 → T2 → Prop where
  | c22 : ∀ a b, R4 (.c6 a b) (.c6 b a)
  | c23 : ∀ a b c, R4 (.c6 (.c6 a b) c) (.c6 a (.c6 b c))
  | c24 : ∀ a, R4 (.c7 (.c7 a)) a
  | c25 : ∀ a b, R4 (.c7 (.c6 a b)) (.c6 (.c7 a) (.c7 b))
  | c26 : ∀ a b c, R4 a b → R4 (.c6 a c) (.c6 b c)
  | c27 : ∀ a b, R4 a b → R4 (.c7 a) (.c7 b)

inductive R5 : T2 → T2 → Prop where
  | c28 : ∀ a, R5 a a
  | c29 : ∀ a b c, R4 a b → R5 b c → R5 a c

open Lean Elab Command
syntax (name := assertKept) "assert_counterexample_kept" : command
@[command_elab assertKept] unsafe def elabAssertKept : CommandElab := fun _ => do
  let cfg ← `(Specimen.Tactic.sizeConfig| (min := 1, max := 8, tests := 100))
  let prop ← ofExcept (Parser.runParserCategory (← getEnv) `term
    "∀ t u, R3 t → R5 t u → f3 u = T1.c1")
  let run ← Specimen.Tactic.runSpecimenTest (some cfg.raw) ⟨prop⟩ true
  unless run.counterexample?.isSome do throwError "Lost the counterexample: {run.report.message}"

set_option specimen.emitBasalt true
set_option specimen.testSeed 20261202
set_option specimen.shrinkTimeoutMs 500
assert_counterexample_kept

end ShrinkTimeoutTest
