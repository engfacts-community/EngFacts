/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.Uncertainty

/-!
# Tolerance certificates (JSON)

A `tolerance` certificate claims that a weighted sum of parts stays within limits.

```json
{ "kind": "tolerance", "parts": [{"weight": {}, "nominal": {}, "tolerance": {}}],
  "low": {}, "high": {} }
```

## Main definitions

* `Cert.ToleranceLit`, `Cert.VerifiedTolerance`, `Cert.verifyToleranceJson`.

## Main statements

* `Cert.VerifiedTolerance.mem`: what is proved.

## Implementation notes

Worst case, for every value of the parts within their tolerances.

## Tags

certificate, JSON, tolerance
-/

open Lean Finset

namespace Englib.Cert

/-- A part (raw). -/
structure PartLit where
  /-- Weight in the sum. -/
  weight : RatLit
  /-- Nominal value. -/
  nominal : RatLit
  /-- Tolerance. -/
  tolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure ToleranceLit where
  /-- Must be `"tolerance"`. -/
  kind : String
  /-- Parts. -/
  parts : Array PartLit
  /-- Lowest allowed sum. -/
  low : RatLit
  /-- Highest allowed sum. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified tolerance certificate. -/
structure VerifiedTolerance where
  /-- Number of parts. -/
  n : ℕ
  /-- The parts. -/
  stack : Uncertainty.Stack n
  /-- **Proof** of the check. -/
  ok : stack.Check

/-- **The sum is within its limits.** -/
theorem VerifiedTolerance.mem (V : VerifiedTolerance) {x : Fin V.n → ℝ}
    (hx : ∀ i, |x i - V.stack.nominal i| ≤ V.stack.tolerance i) :
    (V.stack.low : ℝ) ≤ ∑ i, (V.stack.weight i : ℝ) * x i ∧
      ∑ i, (V.stack.weight i : ℝ) * x i ≤ V.stack.high := Uncertainty.Stack.mem V.ok hx

/-- Validate a raw `tolerance` certificate. -/
def verifyTolerance (c : ToleranceLit) : Except String VerifiedTolerance := do
  unless c.kind = "tolerance" do throw s!"kind: expected \"tolerance\", got \"{c.kind}\""
  checkVector "limits" #[c.low, c.high] 2
  if c.parts.isEmpty then throw "parts: none given"
  for x in c.parts, i in [0:c.parts.size] do
    checkVector s!"parts[{i}]" #[x.weight, x.nominal, x.tolerance] 3
  let t : Uncertainty.Stack c.parts.size := ⟨fun i => c.parts[i].weight.toRat,
    fun i => c.parts[i].nominal.toRat, fun i => c.parts[i].tolerance.toRat, c.low.toRat,
    c.high.toRat⟩
  if h : t.Check then pure ⟨_, t, h⟩
  else
    unless decide (∀ i, 0 ≤ t.tolerance i) do throw "parts: a tolerance is negative"
    throw (s!"the sum can be anywhere from {t.middle - t.worst} to {t.middle + t.worst}, " ++
      s!"beyond the limits {t.low} and {t.high}")

/-- Parse a JSON string and `verifyTolerance` it. -/
def verifyToleranceJson (s : String) : Except String VerifiedTolerance := do
  let j ← Json.parse s
  let c ← fromJson? (α := ToleranceLit) j
  verifyTolerance c

end Englib.Cert
