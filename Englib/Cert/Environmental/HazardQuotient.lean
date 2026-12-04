/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Environmental.HazardQuotient

/-!
# Hazard index certificates (JSON)

A `hazard` certificate claims that the hazard index of a site, the sum of the hazard quotients of
several chemicals for one way of exposure, is at most 1.

```json
{ "kind": "hazard", "conc": [], "rfd": [], "intake": {}, "frequency": {}, "duration": {},
  "bodyWeight": {}, "averaging": {} }
```

Units, for soil eaten by a child for example: mg/kg, mg/(kg day), kg/day, days/year, years, kg,
days. The reference doses and the exposure values come from the method of the agency the user
follows. Adding the quotients assumes the chemicals act on the same organ; this screens, it does not
prove that a site is safe.

## Main definitions

* `Cert.HazardLit`, `Cert.VerifiedHazard`, `Cert.verifyHazardJson`.

## Main statements

* `Cert.VerifiedHazard.index_le`: **the hazard index is at most 1**, also for any lower
  concentrations.

## Tags

certificate, JSON, risk assessment, hazard index, contaminated land
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HazardLit where
  /-- Must be `"hazard"`. -/
  kind : String
  /-- Concentration of each chemical. -/
  conc : Array RatLit
  /-- Reference dose of each chemical. -/
  rfd : Array RatLit
  /-- Intake rate. -/
  intake : RatLit
  /-- Exposure frequency. -/
  frequency : RatLit
  /-- Exposure duration. -/
  duration : RatLit
  /-- Body weight. -/
  bodyWeight : RatLit
  /-- Averaging time. -/
  averaging : RatLit
  deriving FromJson, ToJson, Repr

/-- Hazard index of the concentrations `C` with the reference doses `R`. -/
def hazardIndex {n : ℕ} (C R : Fin n → ℚ) (IR EF ED BW AT : ℚ) : ℚ :=
  ∑ i, HazardQuotient.hazard (HazardQuotient.dose (C i) IR EF ED BW AT) (R i)

/-- A verified hazard certificate. -/
structure VerifiedHazard where
  /-- Number of chemicals. -/
  n : ℕ
  /-- Concentrations. -/
  C : Fin n → ℚ
  /-- Reference doses. -/
  R : Fin n → ℚ
  /-- Intake rate. -/
  IR : ℚ
  /-- Frequency. -/
  EF : ℚ
  /-- Duration. -/
  ED : ℚ
  /-- Body weight. -/
  BW : ℚ
  /-- Averaging time. -/
  AT : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < BW * AT ∧ 0 ≤ IR * EF * ED ∧ (∀ i, 0 < R i) ∧ hazardIndex C R IR EF ED BW AT ≤ 1

/-- **The hazard index is at most 1**, also for any lower concentrations. -/
theorem VerifiedHazard.index_le (V : VerifiedHazard) {C : Fin V.n → ℚ} (h : ∀ i, C i ≤ V.C i) :
    hazardIndex C V.R V.IR V.EF V.ED V.BW V.AT ≤ 1 := by
  obtain ⟨hB, hI, hR, hH⟩ := V.ok
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hH
  unfold HazardQuotient.hazard HazardQuotient.dose
  apply div_le_div_of_nonneg_right _ (hR i).le
  apply div_le_div_of_nonneg_right _ hB.le
  have := mul_le_mul_of_nonneg_right (h i) hI
  nlinarith

/-- Validate a raw `hazard` certificate. -/
def verifyHazard (c : HazardLit) : Except String VerifiedHazard := do
  unless c.kind = "hazard" do throw s!"kind: expected \"hazard\", got \"{c.kind}\""
  let n := c.conc.size
  if n = 0 then throw "conc: no chemical given"
  checkVector "conc" c.conc n
  checkVector "rfd" c.rfd n
  checkVector "exposure" #[c.intake, c.frequency, c.duration, c.bodyWeight, c.averaging] 5
  let C : Fin n → ℚ := fun i => vecEntry c.conc i
  let R : Fin n → ℚ := fun i => vecEntry c.rfd i
  let IR := c.intake.toRat
  let EF := c.frequency.toRat
  let ED := c.duration.toRat
  let BW := c.bodyWeight.toRat
  let AT := c.averaging.toRat
  if h : 0 < BW * AT ∧ 0 ≤ IR * EF * ED ∧ (∀ i, 0 < R i) ∧ hazardIndex C R IR EF ED BW AT ≤ 1 then
    pure ⟨n, C, R, IR, EF, ED, BW, AT, h⟩
  else
    unless decide (0 < BW * AT ∧ 0 ≤ IR * EF * ED) do
      throw "exposure: body weight and averaging time must be positive, the others not negative"
    unless decide (∀ i, 0 < R i) do throw "rfd: every reference dose must be positive"
    throw s!"the hazard index is {showDec (hazardIndex C R IR EF ED BW AT) 3}, above 1"

/-- Parse a JSON string and `verifyHazard` it. -/
def verifyHazardJson (s : String) : Except String VerifiedHazard := do
  let j ← Json.parse s
  let c ← fromJson? (α := HazardLit) j
  verifyHazard c

end Englib.Cert
