/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.OtherEngineering.Conveyor

/-!
# Conveyor certificates (JSON)

A `conveyor` certificate claims that a belt conveyor carries at least a required mass flow.

```json
{ "kind": "conveyor", "density": {}, "area": {}, "speed": {}, "demand": {} }
```

Units: kg/m³ (bulk density), m² (filled cross-section), m/s, kg/s. The filled cross-section
depends on the belt and the material and is an input.

## Main definitions

* `Cert.ConveyorLit`, `Cert.VerifiedConveyor`, `Cert.verifyConveyorJson`.

## Main statements

* `Cert.VerifiedConveyor.fast_enough`: **the belt runs at least at `Q / (ρ A)`**.

## Tags

certificate, JSON, conveyor, bulk material
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ConveyorLit where
  /-- Must be `"conveyor"`. -/
  kind : String
  /-- Bulk density (kg/m³). -/
  density : RatLit
  /-- Filled cross-section (m²). -/
  area : RatLit
  /-- Belt speed (m/s). -/
  speed : RatLit
  /-- Mass flow required (kg/s). -/
  demand : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified conveyor certificate. -/
structure VerifiedConveyor where
  /-- Bulk density. -/
  ρ : ℚ
  /-- Filled cross-section. -/
  A : ℚ
  /-- Speed. -/
  v : ℚ
  /-- Demand. -/
  Q : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < ρ ∧ 0 < A ∧ Q ≤ Conveyor.flow ρ A v

/-- **The belt runs at least at the speed `Q / (ρ A)`.** -/
theorem VerifiedConveyor.fast_enough (V : VerifiedConveyor) : V.Q / (V.ρ * V.A) ≤ V.v :=
  (Conveyor.enough_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

/-- Validate a raw `conveyor` certificate. -/
def verifyConveyor (c : ConveyorLit) : Except String VerifiedConveyor := do
  unless c.kind = "conveyor" do throw s!"kind: expected \"conveyor\", got \"{c.kind}\""
  checkVector "data" #[c.density, c.area, c.speed, c.demand] 4
  let ρ := c.density.toRat
  let A := c.area.toRat
  let v := c.speed.toRat
  let Q := c.demand.toRat
  if h : 0 < ρ ∧ 0 < A ∧ Q ≤ Conveyor.flow ρ A v then pure ⟨ρ, A, v, Q, h⟩
  else
    unless decide (0 < ρ ∧ 0 < A) do throw "density, area: must be positive"
    throw s!"the belt carries {showDec (Conveyor.flow ρ A v) 2} kg/s; a speed of at least {
      showDecUp (Q / (ρ * A)) 3} m/s is needed"

/-- Parse a JSON string and `verifyConveyor` it. -/
def verifyConveyorJson (s : String) : Except String VerifiedConveyor := do
  let j ← Json.parse s
  let c ← fromJson? (α := ConveyorLit) j
  verifyConveyor c

end Englib.Cert
