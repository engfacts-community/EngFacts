/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Maritime.FreshWater

/-!
# Draught certificates (JSON)

A `draught` certificate claims that a ship loaded to a draught in sea water stays within its
largest draught when it sails into less dense water (a river port, a lake).

```json
{ "kind": "draught", "draught": {}, "density": {}, "lowestDensity": {}, "maxDraught": {} }
```

Units: m, kg/m³, kg/m³, m. The hull is taken as wall-sided near the waterline. The largest draught
comes from the load line rules or the port; this check is not a load line survey.

## Main definitions

* `Cert.DraughtLit`, `Cert.VerifiedDraught`, `Cert.verifyDraughtJson`.

## Main statements

* `Cert.VerifiedDraught.within`: **in any water at least as dense as `lowestDensity`, the draught
  is at most the largest one**.

## Tags

certificate, JSON, draught, fresh water allowance, load line
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DraughtLit where
  /-- Must be `"draught"`. -/
  kind : String
  /-- Draught measured (m). -/
  draught : RatLit
  /-- Density of the water where it was measured (kg/m³). -/
  density : RatLit
  /-- Lowest density of water on the route (kg/m³). -/
  lowestDensity : RatLit
  /-- Largest draught allowed (m). -/
  maxDraught : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified draught certificate. -/
structure VerifiedDraught where
  /-- Draught measured. -/
  T : ℚ
  /-- Density there. -/
  ρ : ℚ
  /-- Lowest density. -/
  ρmin : ℚ
  /-- Largest draught. -/
  Tmax : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < ρmin ∧ 0 ≤ T ∧ 0 ≤ ρ ∧ FreshWater.draught T ρ ρmin ≤ Tmax

/-- **In any water at least as dense as `lowestDensity`, the draught is at most the largest
one.** -/
theorem VerifiedDraught.within (V : VerifiedDraught) {d : ℚ} (h : V.ρmin ≤ d) :
    FreshWater.draught V.T V.ρ d ≤ V.Tmax := by
  obtain ⟨h0, hT, hρ, hok⟩ := V.ok
  exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hT hρ) h0 h) hok

/-- Validate a raw `draught` certificate. -/
def verifyDraught (c : DraughtLit) : Except String VerifiedDraught := do
  unless c.kind = "draught" do throw s!"kind: expected \"draught\", got \"{c.kind}\""
  checkVector "data" #[c.draught, c.density, c.lowestDensity, c.maxDraught] 4
  let T := c.draught.toRat
  let ρ := c.density.toRat
  let ρmin := c.lowestDensity.toRat
  let Tmax := c.maxDraught.toRat
  if h : 0 < ρmin ∧ 0 ≤ T ∧ 0 ≤ ρ ∧ FreshWater.draught T ρ ρmin ≤ Tmax then
    pure ⟨T, ρ, ρmin, Tmax, h⟩
  else
    unless decide (0 < ρmin ∧ 0 ≤ T ∧ 0 ≤ ρ) do
      throw "draught, densities: must be positive"
    throw s!"in water of {showDec ρmin 0} kg/m³ the ship floats at \
      {showDec (FreshWater.draught T ρ ρmin) 3} m, deeper than {showDec Tmax 3} m"

/-- Parse a JSON string and `verifyDraught` it. -/
def verifyDraughtJson (s : String) : Except String VerifiedDraught := do
  let j ← Json.parse s
  let c ← fromJson? (α := DraughtLit) j
  verifyDraught c

end Englib.Cert
