/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Materials.ThermalShock

/-!
# Thermal shock certificates (JSON)

A `thermal-shock` certificate claims that a plate held at its edges survives a sudden change of
temperature: the thermal stress stays below the strength.

```json
{ "kind": "thermal-shock", "modulus": {}, "expansion": {}, "poisson": {}, "jump": {},
  "strength": {} }
```

Units: Pa, 1/K, no unit (Poisson ratio), K, Pa. Brittle material, plate fully restrained, the
strength from tests.

## Main definitions

* `Cert.ThermalShockLit`, `Cert.VerifiedThermalShock`, `Cert.verifyThermalShockJson`.

## Main statements

* `Cert.VerifiedThermalShock.within`: **the jump is at most the largest jump allowed**.

## Tags

certificate, JSON, thermal shock, ceramics
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ThermalShockLit where
  /-- Must be `"thermal-shock"`. -/
  kind : String
  /-- Young modulus (Pa). -/
  modulus : RatLit
  /-- Thermal expansion (1/K). -/
  expansion : RatLit
  /-- Poisson ratio. -/
  poisson : RatLit
  /-- Temperature jump (K). -/
  jump : RatLit
  /-- Strength (Pa). -/
  strength : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `thermal-shock` certificate. -/
structure VerifiedThermalShock where
  /-- Young modulus (Pa). -/
  E : ℚ
  /-- Thermal expansion (1/K). -/
  α : ℚ
  /-- Poisson ratio. -/
  ν : ℚ
  /-- Temperature jump (K). -/
  ΔT : ℚ
  /-- Strength (Pa). -/
  σf : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < E * α ∧ ν < 1 ∧ ThermalShock.stress E α ν ΔT ≤ σf

/-- **The jump is at most the largest jump allowed.** -/
theorem VerifiedThermalShock.within (V : VerifiedThermalShock) :
    V.ΔT ≤ ThermalShock.maxJump V.σf V.ν V.E V.α :=
  (ThermalShock.survives_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

/-- Validate a raw `thermal-shock` certificate. -/
def verifyThermalShock (c : ThermalShockLit) : Except String VerifiedThermalShock := do
  unless c.kind = "thermal-shock" do throw s!"kind: expected \"thermal-shock\", got \"{c.kind}\""
  checkVector "data" #[c.modulus, c.expansion, c.poisson, c.jump, c.strength] 5
  let E := c.modulus.toRat
  let α := c.expansion.toRat
  let ν := c.poisson.toRat
  let ΔT := c.jump.toRat
  let σf := c.strength.toRat
  if h : 0 < E * α ∧ ν < 1 ∧ ThermalShock.stress E α ν ΔT ≤ σf then
    pure ⟨E, α, ν, ΔT, σf, h⟩
  else
    unless decide (0 < E * α ∧ ν < 1) do
      throw "modulus and expansion must be positive, poisson below 1"
    throw s!"the largest jump is {showDec (ThermalShock.maxJump σf ν E α) 1} K; the jump is {
      showDec ΔT 1} K"

/-- Parse a JSON string and `verifyThermalShock` it. -/
def verifyThermalShockJson (s : String) : Except String VerifiedThermalShock := do
  let j ← Json.parse s
  let c ← fromJson? (α := ThermalShockLit) j
  verifyThermalShock c

end Englib.Cert
