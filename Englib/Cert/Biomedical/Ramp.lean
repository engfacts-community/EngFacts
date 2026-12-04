/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Biomedical.Ramp

/-!
# Ramp certificates (JSON)

A `ramp` certificate claims that a ramp is no steeper than the largest slope allowed.

```json
{ "kind": "ramp", "rise": {}, "run": {}, "maxSlope": {} }
```

Units: m, m, and the slope as rise over run. The largest slope comes from the accessibility rule
that applies (it depends on the country and on the length of the ramp).

## Main definitions

* `Cert.RampLit`, `Cert.VerifiedRamp`, `Cert.verifyRampJson`.

## Main statements

* `Cert.VerifiedRamp.long_enough`: **the ramp is at least as long as the shortest one allowed**.

## Tags

certificate, JSON, accessibility, ramp, wheelchair
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RampLit where
  /-- Must be `"ramp"`. -/
  kind : String
  /-- Height climbed (m). -/
  rise : RatLit
  /-- Horizontal length (m). -/
  run : RatLit
  /-- Largest slope allowed. -/
  maxSlope : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified ramp certificate. -/
structure VerifiedRamp where
  /-- Rise. -/
  h : ℚ
  /-- Run. -/
  L : ℚ
  /-- Largest slope. -/
  s : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < s ∧ 0 < L ∧ h / L ≤ s

/-- **The ramp is at least as long as the shortest one allowed.** -/
theorem VerifiedRamp.long_enough (V : VerifiedRamp) : Ramp.minRun V.h V.s ≤ V.L :=
  (Ramp.slope_ok_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

/-- Validate a raw `ramp` certificate. -/
def verifyRamp (c : RampLit) : Except String VerifiedRamp := do
  unless c.kind = "ramp" do throw s!"kind: expected \"ramp\", got \"{c.kind}\""
  checkVector "data" #[c.rise, c.run, c.maxSlope] 3
  let h := c.rise.toRat
  let L := c.run.toRat
  let s := c.maxSlope.toRat
  if hok : 0 < s ∧ 0 < L ∧ h / L ≤ s then pure ⟨h, L, s, hok⟩
  else
    unless decide (0 < s ∧ 0 < L) do throw "run, maxSlope: must be positive"
    throw s!"the ramp is too steep; it must be at least {showDecUp (Ramp.minRun h s) 2} m long"

/-- Parse a JSON string and `verifyRamp` it. -/
def verifyRampJson (s : String) : Except String VerifiedRamp := do
  let j ← Json.parse s
  let c ← fromJson? (α := RampLit) j
  verifyRamp c

end Englib.Cert
