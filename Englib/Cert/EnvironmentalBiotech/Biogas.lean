/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.EnvironmentalBiotech.Biogas

/-!
# Biogas certificates (JSON)

A `biogas` certificate claims that the feed of a digester gives at least the energy needed.

```json
{ "kind": "biogas", "solids": {}, "methaneYield": {}, "heatingValue": {}, "energy": {} }
```

Units: kg of volatile solids, m³ of methane per kg, MJ per m³, MJ. The methane yield is measured on
the feed.

## Main definitions

* `Cert.BiogasLit`, `Cert.VerifiedBiogas`, `Cert.verifyBiogasJson`.

## Main statements

* `Cert.VerifiedBiogas.enough`: **the feed is at least `E / (B H)`**.

## Tags

certificate, JSON, biogas, anaerobic digestion
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BiogasLit where
  /-- Must be `"biogas"`. -/
  kind : String
  /-- Volatile solids fed (kg). -/
  solids : RatLit
  /-- Methane yield (m³/kg). -/
  methaneYield : RatLit
  /-- Heating value (MJ/m³). -/
  heatingValue : RatLit
  /-- Energy needed (MJ). -/
  energy : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `biogas` certificate. -/
structure VerifiedBiogas where
  /-- Volatile solids fed (kg). -/
  VS : ℚ
  /-- Methane yield (m³/kg). -/
  B : ℚ
  /-- Heating value (MJ/m³). -/
  H : ℚ
  /-- Energy needed (MJ). -/
  E : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < B * H ∧ E ≤ Biogas.energy VS B H

/-- **The feed is at least `E / (B H)`.** -/
theorem VerifiedBiogas.enough (V : VerifiedBiogas) : V.E / (V.B * V.H) ≤ V.VS :=
  (Biogas.enough_iff V.ok.1).1 V.ok.2

/-- Validate a raw `biogas` certificate. -/
def verifyBiogas (c : BiogasLit) : Except String VerifiedBiogas := do
  unless c.kind = "biogas" do throw s!"kind: expected \"biogas\", got \"{c.kind}\""
  checkVector "data" #[c.solids, c.methaneYield, c.heatingValue, c.energy] 4
  let VS := c.solids.toRat
  let B := c.methaneYield.toRat
  let H := c.heatingValue.toRat
  let E := c.energy.toRat
  if h : 0 < B * H ∧ E ≤ Biogas.energy VS B H then
    pure ⟨VS, B, H, E, h⟩
  else
    unless decide (0 < B * H) do throw "methaneYield, heatingValue: must be positive"
    throw s!"the feed gives {showDec (Biogas.energy VS B H) 0} MJ; {showDec E 0} MJ are needed"

/-- Parse a JSON string and `verifyBiogas` it. -/
def verifyBiogasJson (s : String) : Except String VerifiedBiogas := do
  let j ← Json.parse s
  let c ← fromJson? (α := BiogasLit) j
  verifyBiogas c

end Englib.Cert
