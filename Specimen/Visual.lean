import Specimen.ArbitrarySizedSuchThat
import ProofWidgets.Component.HtmlDisplay

/-! # Drawing samples from derived generators

`#draw_samples P count size` runs the generator Specimen derived for `P`, `count` times at `size`,
and draws every success as an SVG card in the infoview. Values are drawn with their `Draw`
instance, or with an explicit function given after `using`:

```lean
#draw_samples (fun p => Walk 5 (4, 4) (0, 0) [(0, 0)] p) 12 30
#draw_samples (fun p => Tiles 8 5 p) 9 6 using drawPic 8 5
```

Failed runs (a `GenError` from the generator) are counted and shown in the header rather than
dropped silently, since the failure rate is part of what the picture says about a generator.
-/

namespace Specimen.Visual

open ProofWidgets Plausible Lean

/-- How to draw one generated value: any HTML, normally a single `<svg>`. -/
class Draw (α : Type) where
  draw : α → Html

/-! ## SVG helpers

The infoview renders HTML through React, so attributes use React's camel-case names
(`strokeWidth`, `textAnchor`, `viewBox`). Colours default to the editor theme's variables so the
pictures read in light and dark themes alike. -/

namespace Svg

def fg : String := "var(--vscode-editor-foreground, #ccc)"
def muted : String := "var(--vscode-descriptionForeground, #888)"
def faint : String := "var(--vscode-editorIndentGuide-background, #444)"

def fmt (x : Float) : String :=
  let r := (x * 100).round / 100
  if r == r.floor then toString r.toUInt64 else toString r

def attrs (xs : List (String × String)) : Array (String × Json) :=
  xs.toArray.map fun (k, v) => (k, Json.str v)

def svg (w h : Float) (kids : Array Html) : Html :=
  .element "svg" (attrs [("viewBox", s!"0 0 {fmt w} {fmt h}"), ("width", fmt w), ("height", fmt h)]
    ++ #[("style", json% {"display": "block", "maxWidth": "100%", "height": "auto"})]) kids

def rect (x y w h : Float) (fill : String) (stroke := "none") (sw : Float := 0) (rx : Float := 0) : Html :=
  .element "rect" (attrs [("x", fmt x), ("y", fmt y), ("width", fmt w), ("height", fmt h),
    ("fill", fill), ("stroke", stroke), ("strokeWidth", fmt sw), ("rx", fmt rx)]) #[]

def line (x1 y1 x2 y2 : Float) (stroke : String) (sw : Float := 1) : Html :=
  .element "line" (attrs [("x1", fmt x1), ("y1", fmt y1), ("x2", fmt x2), ("y2", fmt y2),
    ("stroke", stroke), ("strokeWidth", fmt sw), ("strokeLinecap", "round")]) #[]

def circle (cx cy r : Float) (fill : String) (stroke := "none") (sw : Float := 0) : Html :=
  .element "circle" (attrs [("cx", fmt cx), ("cy", fmt cy), ("r", fmt r), ("fill", fill),
    ("stroke", stroke), ("strokeWidth", fmt sw)]) #[]

def text (x y : Float) (s : String) (fill : String := fg) (size : Float := 11)
    (anchor := "middle") (weight := "normal") : Html :=
  .element "text" (attrs [("x", fmt x), ("y", fmt y), ("fill", fill), ("fontSize", fmt size),
    ("textAnchor", anchor), ("fontWeight", weight),
    ("fontFamily", "var(--vscode-editor-font-family, monospace)")]) #[.text s]

def polyline (pts : List (Float × Float)) (stroke : String) (sw : Float := 2) : Html :=
  let p := " ".intercalate (pts.map fun (x, y) => s!"{fmt x},{fmt y}")
  .element "polyline" (attrs [("points", p), ("fill", "none"), ("stroke", stroke),
    ("strokeWidth", fmt sw), ("strokeLinejoin", "round"), ("strokeLinecap", "round")]) #[]

/-- A hue ramp, `t ∈ [0,1]`, for colouring a sequence (a walk's steps, a tree's depth). -/
def ramp (t : Float) : String :=
  s!"hsl({fmt (200 - 160 * t)}, 70%, 55%)"

end Svg

private def card (body : Html) : Html :=
  .element "div" #[("style", json% {
      "border": "1px solid var(--vscode-panel-border, #444)", "borderRadius": "6px",
      "padding": "8px", "display": "flex", "alignItems": "center", "justifyContent": "center",
      "background": "var(--vscode-editor-background, transparent)" })] #[body]

/-- Run `gen` once from `seed`, without touching Plausible's global generator. -/
def runSeeded {α : Type} (gen : Gen α) (size seed : Nat) : Except GenError α :=
  ReaderT.run (runRandWith seed gen) ⟨size⟩

/-- The successes among `runs` seeded runs of `gen`, for checking a generator's output and
failure rate from `#eval`. -/
def successes {α : Type} (gen : Gen α) (size runs : Nat) (seed : Nat := 1) : List α :=
  (List.range runs).filterMap fun i => (runSeeded gen size (seed + 7919 * i)).toOption

/-- Run `gen` `count` times and lay out the successes as a grid of cards. -/
def drawGen {α : Type} (title : String) (gen : Gen α) (draw : α → Html)
    (count : Nat := 12) (size : Nat := 5) : IO Html := do
  let mut cards : Array Html := #[]
  let mut failures := 0
  -- `Gen.run` draws from Plausible's global generator and only advances it when a run succeeds, so
  -- after one failure every later run would replay the same seed. Seed each run on its own.
  let base := (← IO.monoNanosNow) % 1000000007
  for i in [0:count] do
    match runSeeded gen size (base + 7919 * i) with
    | .ok v => cards := cards.push (card (draw v))
    | .error _ => failures := failures + 1
  let ok := count - failures
  let summary := s!"{ok} of {count} runs produced a value at size {size}" ++
    (if failures == 0 then "." else s!"; {failures} failed inside the generator.")
  return .element "div" #[("style", json% {"display": "flex", "flexDirection": "column", "gap": "8px"})] #[
    .element "div" #[("style", json% {"fontWeight": "bold"})] #[.text title],
    .element "div" #[("style", json% {"color": "var(--vscode-descriptionForeground, #888)", "fontSize": "0.9em"})]
      #[.text summary],
    .element "div" #[("style", json% {"display": "grid",
        "gridTemplateColumns": "repeat(auto-fill, minmax(150px, 1fr))", "gap": "8px"})] cards ]

/-- Samples from the generator Specimen derived for `P`. -/
def drawSamplesWith {α : Type} (P : α → Prop) [ArbitrarySizedSuchThat α P] (title : String)
    (draw : α → Html) (count : Nat := 12) (size : Nat := 5) : IO Html :=
  drawGen title (ArbitrarySizedSuchThat.arbitrarySizedST P size) draw count size

/-- `#draw_samples P [count] [size] [using f]`: draw samples of the derived generator for `P`. -/
syntax (name := drawSamplesCmd) "#draw_samples " term:max (ppSpace num)? (ppSpace num)?
  (" using " term)? : command

open Elab Command in
/- A command elaborator rather than a macro to `#html`: the infoview finds a panel widget by the
canonical source range of the syntax it is attached to, and syntax produced by a macro has none,
so the gallery would be computed and then never shown. -/
@[command_elab drawSamplesCmd]
def elabDrawSamples : CommandElab
  | stx@`(#draw_samples $p $[$c]? $[$s]? $[using $f]?) => do
    let c : Term := c.map (⟨·.raw⟩) |>.getD (Syntax.mkNumLit "12")
    let s : Term := s.map (⟨·.raw⟩) |>.getD (Syntax.mkNumLit "5")
    let title := Syntax.mkStrLit (toString p.raw.prettyPrint)
    let f : Term ← match f with
      | some f => pure f
      | none => `(Specimen.Visual.Draw.draw)
    let t ← `(ProofWidgets.HtmlEval.eval (Specimen.Visual.drawSamplesWith $p $title $f $c $s))
    let ht ← (← liftTermElabM <| ProofWidgets.HtmlCommand.evalCommandMHtml t)
    liftCoreM <| Widget.savePanelWidgetInfo
      (hash ProofWidgets.HtmlDisplayPanel.javascript)
      (return json% { html: $(← Server.rpcEncode ht) })
      stx
  | _ => throwUnsupportedSyntax

end Specimen.Visual
