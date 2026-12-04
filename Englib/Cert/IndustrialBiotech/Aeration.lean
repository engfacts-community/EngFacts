/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.IndustrialBiotech.Aeration

/-!
# Aeration certificates (JSON)

An `aeration` certificate claims that a stirred tank (a fermenter or an aeration basin) supplies
enough oxygen: the steady dissolved oxygen level stays at least at a minimum.

```json
{ "kind": "aeration", "kla": {}, "saturation": {}, "uptake": {}, "minimum": {} }
```

Units: 1/h, mg/L, mg/(L h), mg/L. `kla` is the transfer coefficient of the tank, `saturation` the
oxygen level of water in balance with the gas, `uptake` the largest demand of the microbes.

## Main definitions

* `Cert.AerationLit`, `Cert.VerifiedAeration`, `Cert.verifyAerationJson`.

## Main statements

* `Cert.VerifiedAeration.enough`: **the steady oxygen level is at least the minimum**, also for any
  lower demand.

## Tags

certificate, JSON, aeration, oxygen transfer, kLa, fermenter
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AerationLit where
  /-- Must be `"aeration"`. -/
  kind : String
  /-- Transfer coefficient (1/h). -/
  kla : RatLit
  /-- Saturation level (mg/L). -/
  saturation : RatLit
  /-- Largest oxygen uptake (mg/(L h)). -/
  uptake : RatLit
  /-- Lowest level allowed (mg/L). -/
  minimum : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified aeration certificate. -/
structure VerifiedAeration where
  /-- Transfer coefficient. -/
  kLa : ℚ
  /-- Saturation. -/
  Cs : ℚ
  /-- Uptake. -/
  our : ℚ
  /-- Minimum. -/
  cmin : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < kLa ∧ cmin ≤ Aeration.steady kLa Cs our

/-- **The steady oxygen level is at least the minimum**, also for any lower demand. -/
theorem VerifiedAeration.enough (V : VerifiedAeration) {our : ℚ} (h : our ≤ V.our) :
    V.cmin ≤ Aeration.steady V.kLa V.Cs our := by
  refine V.ok.2.trans ?_
  unfold Aeration.steady
  have := div_le_div_of_nonneg_right h V.ok.1.le
  linarith

/-- Validate a raw `aeration` certificate. -/
def verifyAeration (c : AerationLit) : Except String VerifiedAeration := do
  unless c.kind = "aeration" do throw s!"kind: expected \"aeration\", got \"{c.kind}\""
  checkVector "data" #[c.kla, c.saturation, c.uptake, c.minimum] 4
  let kLa := c.kla.toRat
  let Cs := c.saturation.toRat
  let our := c.uptake.toRat
  let cmin := c.minimum.toRat
  if h : 0 < kLa ∧ cmin ≤ Aeration.steady kLa Cs our then pure ⟨kLa, Cs, our, cmin, h⟩
  else
    unless decide (0 < kLa) do throw "kla: must be positive"
    throw s!"the oxygen settles at {showDec (Aeration.steady kLa Cs our) 2} mg/L, below \
      {showDec cmin 2} mg/L; kLa must be at least {showDecUp (our / (Cs - cmin)) 1} per hour"

/-- Parse a JSON string and `verifyAeration` it. -/
def verifyAerationJson (s : String) : Except String VerifiedAeration := do
  let j ← Json.parse s
  let c ← fromJson? (α := AerationLit) j
  verifyAeration c

end Englib.Cert
