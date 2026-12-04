/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.Formula

/-!
# Robust check certificates (JSON)

A `robust` certificate claims that a design formula stays within limits for every value of its
inputs in their ranges: a strength between its low and high value, a load between its bounds, a
dimension within its tolerance.

```json
{ "kind": "robust", "formula": {"op": "mul", "args": [{"input": 0}, {"const": {}}]},
  "inputs": [{"name": "load", "lo": {}, "hi": {}}], "low": {}, "high": {} }
```

A formula is `{"input": i}`, `{"const": q}`, `{"op": o, "args": [...]}` with `o` one of `add`,
`sub`, `mul`, `div` (two arguments), `neg`, `sqrt`, `exp` or `log` (one), or
`{"op": "pow", "args": [a], "n": k}`. `low`
and `high` are optional; at least one is needed. The checker computes an interval for the formula
with exact fractions. If it is too wide (an input appears several times), split the ranges and
send one certificate per piece.

## Main definitions

* `Cert.RobustLit`, `Cert.VerifiedRobust`, `Cert.verifyRobustJson`, `Cert.parseFormula`.

## Main statements

* `Cert.VerifiedRobust.holds`: **for every real input in its range, the formula is within the
  limits**.

## Tags

certificate, JSON, robust design, interval arithmetic, tolerance
-/

open Lean

namespace Englib.Cert

/-- An input and its range. -/
structure InputLit where
  /-- Name (for messages). -/
  name : String := ""
  /-- Lowest value. -/
  lo : RatLit
  /-- Highest value. -/
  hi : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure RobustLit where
  /-- Must be `"robust"`. -/
  kind : String
  /-- The formula (JSON tree). -/
  formula : Json
  /-- Inputs and their ranges. -/
  inputs : Array InputLit
  /-- Lowest value allowed (optional). -/
  low : Option RatLit := none
  /-- Highest value allowed (optional). -/
  high : Option RatLit := none
  deriving FromJson, ToJson

/-- Read a formula from its JSON tree (the result is checked by the proof, not trusted). -/
partial def parseFormula (j : Json) : Except String Formula := do
  if let .ok i := j.getObjValAs? Nat "input" then return .var i
  if let .ok q := j.getObjValAs? RatLit "const" then
    if q.den = 0 then throw "formula: zero denominator"
    return .const q.toRat
  let op ← j.getObjValAs? String "op"
  let args ← j.getObjValAs? (Array Json) "args"
  let arg (k : Nat) : Except String Formula := do
    match args[k]? with
    | some a => parseFormula a
    | none => throw s!"formula: {op} needs more arguments"
  match op with
  | "add" => return .add (← arg 0) (← arg 1)
  | "sub" => return .sub (← arg 0) (← arg 1)
  | "mul" => return .mul (← arg 0) (← arg 1)
  | "div" => return .div (← arg 0) (← arg 1)
  | "neg" => return .neg (← arg 0)
  | "sqrt" => return .sqrt (← arg 0)
  | "exp" => return .exp (← arg 0)
  | "log" => return .log (← arg 0)
  | "pow" => return .pow (← arg 0) (← j.getObjValAs? Nat "n")
  | o => throw s!"formula: unknown operation {o}"

/-- A verified robust check. -/
structure VerifiedRobust where
  /-- The formula. -/
  f : Formula
  /-- Ranges of the inputs. -/
  box : Array (Interval ℚ)
  /-- Enclosure of the formula. -/
  I : Interval ℚ
  /-- Lowest value allowed. -/
  low : Option ℚ
  /-- Highest value allowed. -/
  high : Option ℚ
  /-- **Proof** that `I` encloses the formula. -/
  hI : Formula.enclose box f = some I
  /-- **Proof** of the limits. -/
  ok : (∀ l ∈ low, l ≤ I.lo) ∧ ∀ u ∈ high, I.hi ≤ u

/-- **For every real input in its range, the formula is within the limits.** -/
theorem VerifiedRobust.holds (V : VerifiedRobust) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    (∀ l ∈ V.low, (l : ℝ) ≤ V.f.eval x) ∧ ∀ u ∈ V.high, V.f.eval x ≤ u :=
  ⟨fun l hl => Formula.ge_of_enclose hx V.hI (V.ok.1 l hl),
    fun u hu => Formula.le_of_enclose hx V.hI (V.ok.2 u hu)⟩

/-- Validate a raw `robust` certificate. -/
def verifyRobust (c : RobustLit) : Except String VerifiedRobust := do
  unless c.kind = "robust" do throw s!"kind: expected \"robust\", got \"{c.kind}\""
  let f ← parseFormula c.formula
  for inp in c.inputs, k in [0:c.inputs.size] do
    checkVector s!"inputs[{k}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"input {inp.name}: lo is above hi"
  if c.low.isNone ∧ c.high.isNone then throw "low, high: give at least one limit"
  let low := c.low.map RatLit.toRat
  let high := c.high.map RatLit.toRat
  if let some l := c.low then checkVector "low" #[l] 1
  if let some u := c.high then checkVector "high" #[u] 1
  let box : Array (Interval ℚ) := c.inputs.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  match hI : Formula.enclose box f with
  | none => throw s!"formula: an input is missing, a divisor range contains 0, a square root {
      ""}range goes below 0, or a logarithm range is not above 0"
  | some I =>
    if h : (∀ l ∈ low, l ≤ I.lo) ∧ ∀ u ∈ high, I.hi ≤ u then
      pure ⟨f, box, I, low, high, hI, h⟩
    else
      let hint := "if this range is too wide, split the input ranges"
      throw s!"the formula ranges over [{showDec I.lo 6}, {showDecUp I.hi 6}], beyond the limits; {
        hint}"

/-- Parse a JSON string and `verifyRobust` it. -/
def verifyRobustJson (s : String) : Except String VerifiedRobust := do
  let j ← Json.parse s
  let c ← fromJson? (α := RobustLit) j
  verifyRobust c

end Englib.Cert
