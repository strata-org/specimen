import Specimen
import Specimen.Visual
import Plausible.DeriveArbitrary

/-! # Well-typed terms

A small typed lambda calculus with naturals, booleans, `if` and addition. `HasType Γ e τ` is the
typing judgement; Specimen derives a generator of terms `e` for a given context and type. Each
sample is drawn as its syntax tree, every node coloured by the type it has in context, so a
glance confirms that the generator respected the typing rules. -/

namespace Specimen.Visual.Terms

open Specimen.Visual Svg ProofWidgets Lean Plausible

inductive Ty where
  | nat : Ty
  | bool : Ty
  | arr : Ty → Ty → Ty
  deriving BEq, DecidableEq, Repr, Arbitrary

inductive Tm where
  | lit : Nat → Tm
  | tt : Tm
  | ff : Tm
  | var : Nat → Tm
  | lam : Ty → Tm → Tm
  | app : Tm → Tm → Tm
  | ite : Tm → Tm → Tm → Tm
  | add : Tm → Tm → Tm
  deriving BEq, Repr, Arbitrary

inductive Lookup : List Ty → Nat → Ty → Prop where
  | here : Lookup (τ :: Γ) 0 τ
  | there : Lookup Γ n τ → Lookup (σ :: Γ) (n + 1) τ

inductive HasType : List Ty → Tm → Ty → Prop where
  | lit : HasType Γ (.lit n) .nat
  | tt : HasType Γ .tt .bool
  | ff : HasType Γ .ff .bool
  | var : Lookup Γ x τ → HasType Γ (.var x) τ
  | lam : HasType (σ :: Γ) e τ → HasType Γ (.lam σ e) (.arr σ τ)
  | app : HasType Γ a σ → HasType Γ f (.arr σ τ) → HasType Γ (.app f a) τ
  | ite : HasType Γ c .bool → HasType Γ t τ → HasType Γ e τ → HasType Γ (.ite c t e) τ
  | add : HasType Γ a .nat → HasType Γ b .nat → HasType Γ (.add a b) .nat

set_option specimen.autoDeriveDeps true
set_option specimen.multiOutput true

derive_mutual
  (fun Γ τ => ∃ (e : Tm), HasType Γ e τ)

/-! ## Drawing -/

def Ty.show : Ty → String
  | .nat => "ℕ"
  | .bool => "𝔹"
  | .arr (.arr a b) c => s!"({(Ty.arr a b).show})→{c.show}"
  | .arr a c => s!"{a.show}→{c.show}"

def infer (Γ : List Ty) : Tm → Option Ty
  | .lit _ => some .nat
  | .tt | .ff => some .bool
  | .var x => Γ[x]?
  | .lam σ e => (infer (σ :: Γ) e).map (.arr σ)
  | .app f _ => match infer Γ f with | some (.arr _ τ) => some τ | _ => none
  | .ite _ t _ => infer Γ t
  | .add .. => some .nat

def tyColor : Option Ty → String
  | some .nat => "hsl(205, 75%, 55%)"
  | some .bool => "hsl(38, 90%, 55%)"
  | some (.arr ..) => "hsl(285, 55%, 62%)"
  | none => "hsl(0, 70%, 55%)"

/-- A laid-out node: label, type, position in leaf units and depth, then its children. -/
structure Node where
  label : String
  ty : Option Ty
  x : Float
  depth : Nat
  kids : List Node
  deriving Inhabited

/-- Lay out by leaf order: each leaf takes the next column, a parent sits over its children. -/
partial def layout (Γ : List Ty) (e : Tm) (depth : Nat) (next : Nat) : Node × Nat :=
  let ty := infer Γ e
  let leaf (l : String) : Node × Nat := (⟨l, ty, next.toFloat, depth, []⟩, next + 1)
  let inner (l : String) (cs : List (List Ty × Tm)) : Node × Nat := Id.run do
    let mut n := next
    let mut kids : List Node := []
    for (Γ', c) in cs do
      let (k, n') := layout Γ' c (depth + 1) n
      kids := kids ++ [k]; n := n'
    let xs := kids.map (·.x)
    let x := (xs.headD 0 + xs.getLastD 0) / 2
    return (⟨l, ty, x, depth, kids⟩, n)
  match e with
  | .lit k => leaf (toString k)
  | .tt => leaf "true"
  | .ff => leaf "false"
  | .var i => leaf s!"#{i}"
  | .lam σ b => inner s!"λ:{σ.show}" [(σ :: Γ, b)]
  | .app f a => inner "app" [(Γ, f), (Γ, a)]
  | .ite c t f => inner "if" [(Γ, c), (Γ, t), (Γ, f)]
  | .add a b => inner "+" [(Γ, a), (Γ, b)]

partial def Node.maxDepth (n : Node) : Nat := n.kids.foldl (fun m k => max m k.maxDepth) n.depth

partial def Node.render (n : Node) (px : Float → Float) (py : Nat → Float) : List Html :=
  let x := px n.x; let y := py n.depth
  let edges := n.kids.map fun k => line x y (px k.x) (py k.depth) faint 1.5
  let w := max (n.label.length.toFloat * 6.6 + 10) 22
  let me := [rect (x - w / 2) (y - 10) w 20 (tyColor n.ty) (rx := 10),
             text x (y + 4) n.label "#fff" 11 (weight := "bold")]
  edges ++ n.kids.flatMap (·.render px py) ++ me

def drawTerm (Γ : List Ty) (e : Tm) : Html :=
  let (root, leaves) : Node × Nat := layout Γ e 0 0
  let colW : Float := 46
  let rowH : Float := 40
  let w := max (leaves.toFloat * colW) 120
  let h := (root.maxDepth + 1).toFloat * rowH + 4
  let px : Float → Float := fun x => colW / 2 + x * colW + (w - leaves.toFloat * colW) / 2
  let py : Nat → Float := fun d => 16 + d.toFloat * rowH
  .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "alignItems": "center", "gap": "4px"})] #[
    svg w h (root.render px py).toArray,
    .element "span" #[("style", json% {"fontSize": "0.8em", "color": "var(--vscode-descriptionForeground)"})]
      #[.text s!": {(infer Γ e).map Ty.show |>.getD "ill-typed"}"] ]

-- Closed terms of type ℕ → ℕ.
#draw_samples (fun e => HasType [] e (.arr .nat .nat)) 12 4 using drawTerm []

-- Booleans in a context holding one ℕ and one function ℕ → 𝔹.
#draw_samples (fun e => HasType [.nat, .arr .nat .bool] e .bool) 12 4 using drawTerm [.nat, .arr .nat .bool]

end Specimen.Visual.Terms
