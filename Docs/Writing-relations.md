# Writing relations Specimen can test

Specimen tests `∀ x, R x → …` by building values that satisfy `R`.

**Write step-by-step relations plainly.** If `R` is about one value, and each rule either starts somewhere or extends one earlier value, Specimen starts from the first kind of rule and follows the second, trying again when a step fails. It tests the states it passes through. Runs of a system, sorted lists and chains all work this way, and the conditions can be written as they come:

```lean
inductive Reach : World → Prop where
  | init : Reach start
  | move (w : World) (who : Person) : Reach w → allowed w who = true → Reach (move w who)
```

Rule out a step that cannot happen with a premise, as `allowed` does here. A step that is allowed but changes nothing wastes the walk.

**Other relations are built from the last rule back.** These are relations about several values, and relations with rules that join two earlier values, such as trees. There a failed premise throws away everything the rule has built, so:
- Put alternatives that may not apply in a relation of their own, with one rule each. When one fails, another is tried and the rest is kept.
- Do not guess a value and then check it. Replace `free h r = true`, where only the check constrains `r`, by a relation with one rule for each `r` it could be.

**Relations run in any direction, functions only forwards.** Given `y`, Specimen can find an `x` with `x ≤ y` or `Le x y` directly. For an equation such as `f x = true` or `l = xs ++ ys` it has to guess the unknowns and check. So state a condition that has to be solved for as a relation, or as a comparison, and use functions for what is computed from values already known. To take an element out of a list, write a relation with a rule for the first element and a rule for a later one.

**When a theorem is barely tested,** few of the values built meet its other premises. The result is not evidence until this is fixed, and adding theorems or rereading will not fix it. Make the steps that lead to those values easier to take, or state the theorem with fewer premises.

**Keep to first-order data.** No functions inside datatypes, and no `∀` or `∃` inside a premise. Make an `∃` variable an argument of the rule. If a definition was given to you and must stay, leave it and write your own relation beside it.

**A pass says only that the values tried were fine.** To see whether the interesting ones are being tried, test a statement that should be false, such as "no list in `Asc` has three elements". If it passes, the relation is hard to build values for.
