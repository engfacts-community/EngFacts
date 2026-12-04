/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Aerospace.StallSpeed

/-!
# Stall certificates (JSON)

A `stall` certificate claims that at a given speed the wing makes at least the lift needed to carry
the weight: the speed is above the stall speed.

```json
{ "kind": "stall", "weight": {}, "density": {}, "area": {}, "liftCoefficient": {}, "speed": {} }
```

Units: N, kg/m³, m², no unit (lift coefficient), m/s. Use the largest lift coefficient of the
configuration (flaps, slats) from tests.

## Main definitions

* `Cert.StallLit`, `Cert.VerifiedStall`, `Cert.verifyStallJson`.

## Main statements

* `Cert.VerifiedStall.above_stall`: **`V² ≥ 2 W / (ρ S C_L)`**.

## Tags

certificate, JSON, lift, stall speed
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StallLit where
  /-- Must be `"stall"`. -/
  kind : String
  /-- Weight (N). -/
  weight : RatLit
  /-- Air density (kg/m³). -/
  density : RatLit
  /-- Wing area (m²). -/
  area : RatLit
  /-- Lift coefficient. -/
  liftCoefficient : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `stall` certificate. -/
structure VerifiedStall where
  /-- Weight (N). -/
  W : ℚ
  /-- Air density (kg/m³). -/
  ρ : ℚ
  /-- Wing area (m²). -/
  S : ℚ
  /-- Lift coefficient. -/
  CL : ℚ
  /-- Speed (m/s). -/
  v : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < ρ ∧ 0 < S ∧ 0 < CL ∧ W ≤ StallSpeed.lift ρ v S CL

/-- **The speed is above the stall speed: `V² ≥ 2 W / (ρ S C_L)`.** -/
theorem VerifiedStall.above_stall (V : VerifiedStall) :
    StallSpeed.stallSq V.W V.ρ V.S V.CL ≤ V.v ^ 2 :=
  (StallSpeed.carries_iff V.ok.1 V.ok.2.1 V.ok.2.2.1).1 V.ok.2.2.2

/-- Validate a raw `stall` certificate. -/
def verifyStall (c : StallLit) : Except String VerifiedStall := do
  unless c.kind = "stall" do throw s!"kind: expected \"stall\", got \"{c.kind}\""
  checkVector "data" #[c.weight, c.density, c.area, c.liftCoefficient, c.speed] 5
  let W := c.weight.toRat
  let ρ := c.density.toRat
  let S := c.area.toRat
  let CL := c.liftCoefficient.toRat
  let v := c.speed.toRat
  if h : 0 < ρ ∧ 0 < S ∧ 0 < CL ∧ W ≤ StallSpeed.lift ρ v S CL then
    pure ⟨W, ρ, S, CL, v, h⟩
  else
    unless decide (0 < ρ ∧ 0 < S ∧ 0 < CL) do
      throw "density, area, liftCoefficient: must be positive"
    throw s!"the lift is {showDec (StallSpeed.lift ρ v S CL) 0} N; the weight is {showDec W 0} N"

/-- Parse a JSON string and `verifyStall` it. -/
def verifyStallJson (s : String) : Except String VerifiedStall := do
  let j ← Json.parse s
  let c ← fromJson? (α := StallLit) j
  verifyStall c

end Englib.Cert
