/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Biomedical.ScaffoldOxygen

/-!
# Scaffold certificates (JSON)

A `scaffold` certificate claims that oxygen reaches every cell of a tissue scaffold fed from one
face: the level stays at or above zero through the whole thickness.

```json
{ "kind": "scaffold", "surface": {}, "consumption": {}, "diffusivity": {}, "thickness": {} }
```

Units: consistent units, for example mol/m³ (level), mol/(m³·s) (consumption), m²/s (diffusivity),
m (thickness). Steady state, constant consumption, far face sealed.

## Main definitions

* `Cert.ScaffoldLit`, `Cert.VerifiedScaffold`, `Cert.verifyScaffoldJson`.

## Main statements

* `Cert.VerifiedScaffold.oxygen_everywhere`: **the oxygen level is not negative at any depth**.

## Tags

certificate, JSON, tissue engineering, oxygen
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ScaffoldLit where
  /-- Must be `"scaffold"`. -/
  kind : String
  /-- Oxygen level at the open face. -/
  surface : RatLit
  /-- Consumption rate. -/
  consumption : RatLit
  /-- Diffusivity. -/
  diffusivity : RatLit
  /-- Thickness. -/
  thickness : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `scaffold` certificate. -/
structure VerifiedScaffold where
  /-- Oxygen level at the open face. -/
  C₀ : ℚ
  /-- Consumption rate. -/
  Q : ℚ
  /-- Diffusivity. -/
  D : ℚ
  /-- Thickness. -/
  L : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < Q ∧ 0 < D ∧ L ^ 2 ≤ 2 * D * C₀ / Q

/-- **The oxygen level is not negative at any depth.** -/
theorem VerifiedScaffold.oxygen_everywhere (V : VerifiedScaffold) (x : ℚ) :
    0 ≤ ScaffoldOxygen.level V.C₀ V.Q V.D V.L x :=
  (ScaffoldOxygen.all_nonneg_iff V.ok.1 V.ok.2.1).2 V.ok.2.2 x

/-- Validate a raw `scaffold` certificate. -/
def verifyScaffold (c : ScaffoldLit) : Except String VerifiedScaffold := do
  unless c.kind = "scaffold" do throw s!"kind: expected \"scaffold\", got \"{c.kind}\""
  checkVector "data" #[c.surface, c.consumption, c.diffusivity, c.thickness] 4
  let C₀ := c.surface.toRat
  let Q := c.consumption.toRat
  let D := c.diffusivity.toRat
  let L := c.thickness.toRat
  if h : 0 < Q ∧ 0 < D ∧ L ^ 2 ≤ 2 * D * C₀ / Q then
    pure ⟨C₀, Q, D, L, h⟩
  else
    unless decide (0 < Q ∧ 0 < D) do throw "consumption, diffusivity: must be positive"
    throw s!"oxygen runs out inside: thickness² is {showDec (L ^ 2) 10}; at most {
      showDec (2 * D * C₀ / Q) 10} is allowed"

/-- Parse a JSON string and `verifyScaffold` it. -/
def verifyScaffoldJson (s : String) : Except String VerifiedScaffold := do
  let j ← Json.parse s
  let c ← fromJson? (α := ScaffoldLit) j
  verifyScaffold c

end Englib.Cert
