/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electrical.Power.Photovoltaic

/-!
# Solar string certificates (JSON)

A `pv-string` certificate claims that a string of solar modules stays below the voltage limit of
the inverter on the coldest day expected.

```json
{ "kind": "pv-string", "inverterMax": {}, "voc": {}, "beta": {}, "tref": {}, "tmin": {},
  "modules": 20 }
```

Units: V, V, 1/K, °C, °C. `voc` is the open-circuit voltage of one module at `tref` (datasheet),
`beta` its temperature coefficient (negative for silicon), `tmin` the coldest cell temperature.

## Main definitions

* `Cert.PVStringLit`, `Cert.VerifiedPVString`, `Cert.verifyPVStringJson`.

## Main statements

* `Cert.VerifiedPVString.safe`: **at any temperature from `tmin` up, the string voltage stays below
  the limit**.

## Tags

certificate, JSON, photovoltaic, string sizing
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PVStringLit where
  /-- Must be `"pv-string"`. -/
  kind : String
  /-- Highest input voltage of the inverter (V). -/
  inverterMax : RatLit
  /-- Open-circuit voltage of one module at `tref` (V). -/
  voc : RatLit
  /-- Temperature coefficient of that voltage (1/K). -/
  beta : RatLit
  /-- Temperature of the datasheet (°C). -/
  tref : RatLit
  /-- Coldest cell temperature expected (°C). -/
  tmin : RatLit
  /-- Modules in series. -/
  modules : Nat
  deriving FromJson, ToJson, Repr

/-- A verified solar string certificate. -/
structure VerifiedPVString where
  /-- Limit of the inverter. -/
  vmax : ℚ
  /-- Voltage of one module at the reference temperature. -/
  voc : ℚ
  /-- Temperature coefficient. -/
  β : ℚ
  /-- Reference temperature. -/
  tref : ℚ
  /-- Coldest temperature. -/
  tmin : ℚ
  /-- Modules in series. -/
  n : ℕ
  /-- **Proof** of the check. -/
  ok : 0 ≤ voc ∧ β ≤ 0 ∧ (n : ℚ) * Photovoltaic.voc voc β tref tmin ≤ vmax

/-- **At any temperature from `tmin` up, the string stays below the limit.** -/
theorem VerifiedPVString.safe (V : VerifiedPVString) {T : ℚ} (hT : V.tmin ≤ T) :
    (V.n : ℚ) * Photovoltaic.voc V.voc V.β V.tref T ≤ V.vmax :=
  le_trans (mul_le_mul_of_nonneg_left (Photovoltaic.voc_anti V.ok.1 V.ok.2.1 hT)
    (Nat.cast_nonneg _)) V.ok.2.2

/-- Validate a raw `pv-string` certificate. -/
def verifyPVString (c : PVStringLit) : Except String VerifiedPVString := do
  unless c.kind = "pv-string" do throw s!"kind: expected \"pv-string\", got \"{c.kind}\""
  checkVector "data" #[c.inverterMax, c.voc, c.beta, c.tref, c.tmin] 5
  let vmax := c.inverterMax.toRat
  let voc := c.voc.toRat
  let β := c.beta.toRat
  let tref := c.tref.toRat
  let tmin := c.tmin.toRat
  let n := c.modules
  if h : 0 ≤ voc ∧ β ≤ 0 ∧ (n : ℚ) * Photovoltaic.voc voc β tref tmin ≤ vmax then
    pure ⟨vmax, voc, β, tref, tmin, n, h⟩
  else
    unless decide (0 ≤ voc ∧ β ≤ 0) do
      throw "voc, beta: the voltage must not be negative and the coefficient not positive"
    let cold := Photovoltaic.voc voc β tref tmin
    let v := (n : ℚ) * cold
    throw s!"at {showDec tmin 1} °C the string reaches {showDec v 1} V, \
      above the limit of {showDec vmax 1} V; at most {Photovoltaic.maxSeries vmax cold} modules fit"

/-- Parse a JSON string and `verifyPVString` it. -/
def verifyPVStringJson (s : String) : Except String VerifiedPVString := do
  let j ← Json.parse s
  let c ← fromJson? (α := PVStringLit) j
  verifyPVString c

end Englib.Cert
