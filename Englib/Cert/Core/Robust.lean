/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.MeanValue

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
`sub`, `mul`, `div` (two arguments), `neg`, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan` or `asin`
(one; angles in radians; `asin` needs an argument range within `[−1, 1]`), or
`{"op": "pow", "args": [a], "n": k}`, or `{"op": "pi"}`, or
`{"op": "table", "args": [a], "points": [[x, y], ...]}` (linear interpolation; the `x` must
increase and cover the range of `a`), or
`{"op": "table2", "args": [a, b], "rows": [{"at": y, "points": [[x, z], ...]}, ...]}` (a table of
two inputs: each row is read at `a`, then a straight line between rows at `b`; the `y` of the
rows must increase and cover the range of `b`, each row must cover the range of `a`).
`low` and `high` are optional; at least one is needed. The checker computes a range for the formula
with exact fractions. If that range is too wide (an input appears several times), the checker
cuts one input range in two (the one whose cut narrows the result most) and checks each half, up
to `split` times deep (default 12, so at most 4096 pieces).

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
  /-- How many times the ranges may be cut in two (default 12). -/
  split : Option Nat := none
  deriving FromJson, ToJson

/-- Read the points `[[x, y], ...]` of a table. -/
def parsePoints (j : Json) : Except String (List (ℚ × ℚ)) := do
  let pts ← j.getObjValAs? (Array (Array RatLit)) "points"
  let mut out : List (ℚ × ℚ) := []
  for p in pts do
    unless p.size = 2 do throw "formula: each table point is [x, y]"
    for q in p do
      if q.den = 0 then throw "formula: zero denominator in a table"
    out := out ++ [(p[0]!.toRat, p[1]!.toRat)]
  return out

/-- Read a formula from its JSON tree (the result is checked by the proof, not trusted). -/
partial def parseFormula (j : Json) : Except String Formula := do
  if let .ok i := j.getObjValAs? Nat "input" then return .var i
  if let .ok q := j.getObjValAs? RatLit "const" then
    if q.den = 0 then throw "formula: zero denominator"
    return .const q.toRat
  let op ← j.getObjValAs? String "op"
  if op = "pi" then return .pi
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
  | "sin" => return .sin (← arg 0)
  | "cos" => return .cos (← arg 0)
  | "atan" => return .atan (← arg 0)
  | "asin" => return .asin (← arg 0)
  | "table" => return .table (← arg 0) (← parsePoints j)
  | "table2" =>
    let rows ← j.getObjValAs? (Array Json) "rows"
    let mut out : List (ℚ × List (ℚ × ℚ)) := []
    for r in rows do
      let y ← r.getObjValAs? RatLit "at"
      if y.den = 0 then throw "formula: zero denominator in a table"
      out := out ++ [(y.toRat, ← parsePoints r)]
    return .table2 (← arg 0) (← arg 1) out
  | "pow" => return .pow (← arg 0) (← j.getObjValAs? Nat "n")
  | o => throw s!"formula: unknown operation {o}"

/-- Largest splitting depth a certificate may ask for (`2²⁰` pieces at most, to bound the time). -/
def maxSplit : ℕ := 20

/-- A verified robust check. -/
structure VerifiedRobust where
  /-- The formula. -/
  f : Formula
  /-- Ranges of the inputs. -/
  box : Array (Interval ℚ)
  /-- Lowest value allowed. -/
  low : Option ℚ
  /-- Highest value allowed. -/
  high : Option ℚ
  /-- Splitting depth used. -/
  depth : ℕ
  /-- Range of the formula on the whole box (for messages; `none` if not computable). -/
  I : Option (Interval ℚ)
  /-- **Proof** of the check. -/
  ok : Formula.checkSplitMV f low high depth box = true

/-- **For every real input in its range, the formula is within the limits.** -/
theorem VerifiedRobust.holds (V : VerifiedRobust) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    (∀ l ∈ V.low, (l : ℝ) ≤ V.f.eval x) ∧ ∀ u ∈ V.high, V.f.eval x ≤ u :=
  Formula.holds_of_checkSplitMV V.depth V.ok hx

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
  let depth := c.split.getD 12
  if maxSplit < depth then throw s!"split: at most {maxSplit}"
  let I := Formula.enclose box f
  if h : Formula.checkSplitMV f low high depth box = true then
    pure ⟨f, box, low, high, depth, I, h⟩
  else
    match I with
    | none => throw s!"formula: an input is missing, a divisor range contains 0, a square root {
        ""}range goes below 0, a logarithm range is not above 0, or a table is read outside its {
        ""}points (or its x do not increase)"
    | some I =>
      let tried := if depth = 0 then "cutting the input ranges was not allowed (split = 0)"
        else s!"cutting the input ranges into up to {2 ^ depth} pieces did not help"
      throw s!"the formula ranges over [{showDec I.lo 6}, {showDecUp I.hi 6}], beyond the limits; {
        tried}"

/-- Parse a JSON string and `verifyRobust` it. -/
def verifyRobustJson (s : String) : Except String VerifiedRobust := do
  let j ← Json.parse s
  let c ← fromJson? (α := RobustLit) j
  verifyRobust c

end Englib.Cert
