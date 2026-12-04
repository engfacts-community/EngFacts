/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.OtherEngineering.Sprayer

/-!
# Sprayer certificates (JSON)

A `sprayer` certificate claims that a sprayer applies no more than the largest rate allowed (for
example the rate on the product label).

```json
{ "kind": "sprayer", "flow": {}, "speed": {}, "width": {}, "maxRate": {} }
```

Units: m³/s (total nozzle flow), m/s, m (swath width), m³ per m² (multiply by 10⁷ for L/ha).

## Main definitions

* `Cert.SprayerLit`, `Cert.VerifiedSprayer`, `Cert.verifySprayerJson`.

## Main statements

* `Cert.VerifiedSprayer.flow_le`: **the flow is at most `R v w`**.

## Tags

certificate, JSON, sprayer, application rate
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SprayerLit where
  /-- Must be `"sprayer"`. -/
  kind : String
  /-- Total nozzle flow (m³/s). -/
  flow : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Swath width (m). -/
  width : RatLit
  /-- Largest rate allowed (m³/m²). -/
  maxRate : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `sprayer` certificate. -/
structure VerifiedSprayer where
  /-- Total nozzle flow (m³/s). -/
  q : ℚ
  /-- Speed (m/s). -/
  v : ℚ
  /-- Swath width (m). -/
  w : ℚ
  /-- Largest rate allowed (m³/m²). -/
  R : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < v ∧ 0 < w ∧ Sprayer.rate q v w ≤ R

/-- **The flow is at most `R v w`.** -/
theorem VerifiedSprayer.flow_le (V : VerifiedSprayer) : V.q ≤ V.R * (V.v * V.w) :=
  (Sprayer.rate_le_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

/-- Validate a raw `sprayer` certificate. -/
def verifySprayer (c : SprayerLit) : Except String VerifiedSprayer := do
  unless c.kind = "sprayer" do throw s!"kind: expected \"sprayer\", got \"{c.kind}\""
  checkVector "data" #[c.flow, c.speed, c.width, c.maxRate] 4
  let q := c.flow.toRat
  let v := c.speed.toRat
  let w := c.width.toRat
  let R := c.maxRate.toRat
  if h : 0 < v ∧ 0 < w ∧ Sprayer.rate q v w ≤ R then
    pure ⟨q, v, w, R, h⟩
  else
    unless decide (0 < v ∧ 0 < w) do throw "speed, width: must be positive"
    throw s!"the rate is {showDecUp (Sprayer.rate q v w * 10000000) 1} L/ha; at most {
      showDec (R * 10000000) 1} L/ha are allowed"

/-- Parse a JSON string and `verifySprayer` it. -/
def verifySprayerJson (s : String) : Except String VerifiedSprayer := do
  let j ← Json.parse s
  let c ← fromJson? (α := SprayerLit) j
  verifySprayer c

end Englib.Cert
