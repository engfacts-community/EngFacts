/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Biomedical.Dosing

/-!
# Dosing certificates (JSON)

A `dosing` certificate claims that repeated doses stay between two concentrations.

```json
{ "kind": "dosing", "dose": {}, "keepLow": {}, "keepHigh": {}, "after": {}, "low": {},
  "high": {} }
```

## Main definitions

* `Cert.DosingLit`, `Cert.VerifiedDosing`, `Cert.verifyDosingJson`.

## Main statements

* `Cert.VerifiedDosing.peak_le`, `trough_ge`: what is proved.

## Implementation notes

Model only, **not medical advice**: the share kept must come from measurements.

## Tags

certificate, JSON, dose
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DosingLit where
  /-- Must be `"dosing"`. -/
  kind : String
  /-- Rise of the concentration after one dose. -/
  dose : RatLit
  /-- Smallest share kept until the next dose. -/
  keepLow : RatLit
  /-- Largest share kept. -/
  keepHigh : RatLit
  /-- Doses after which the drug must work. -/
  after : Nat
  /-- Lowest concentration that works. -/
  low : RatLit
  /-- Highest allowed concentration. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified dosing certificate. -/
structure VerifiedDosing where
  /-- The data. -/
  data : Dosing.Plan
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **No peak is above the limit.** -/
theorem VerifiedDosing.peak_le (V : VerifiedDosing) {r : ℝ} (hl : (V.data.keepLow : ℝ) ≤ r)
    (hr : r ≤ V.data.keepHigh) (n : ℕ) : Dosing.peak (V.data.dose : ℝ) r n ≤ V.data.high :=
  Dosing.Plan.peak_le V.ok hl hr n

/-- **Enough is left** before every later dose. -/
theorem VerifiedDosing.trough_ge (V : VerifiedDosing) {r : ℝ} (hl : (V.data.keepLow : ℝ) ≤ r)
    {n : ℕ} (hn : V.data.after ≤ n) :
    (V.data.low : ℝ) ≤ r * Dosing.peak (V.data.dose : ℝ) r n := Dosing.Plan.trough_ge V.ok hl hn

/-- Validate a raw `dosing` certificate. -/
def verifyDosing (c : DosingLit) : Except String VerifiedDosing := do
  unless c.kind = "dosing" do throw s!"kind: expected \"dosing\", got \"{c.kind}\""
  checkVector "data" #[c.dose, c.keepLow, c.keepHigh, c.low, c.high] 5
  let p : Dosing.Plan := ⟨c.dose.toRat, c.keepLow.toRat, c.keepHigh.toRat, c.after, c.low.toRat,
    c.high.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: a value is out of its meaning"
    if p.high < p.dose / (1 - p.keepHigh) then
      throw s!"peaks can reach {p.dose / (1 - p.keepHigh)}, more than {p.high}"
    throw s!"only {p.keepLow * Dosing.peak p.dose p.keepLow p.after} may be left, less than {p.low}"

/-- Parse a JSON string and `verifyDosing` it. -/
def verifyDosingJson (s : String) : Except String VerifiedDosing := do
  let j ← Json.parse s
  let c ← fromJson? (α := DosingLit) j
  verifyDosing c

end Englib.Cert
