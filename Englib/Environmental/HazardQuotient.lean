/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Health risk of a contaminant

A person takes in a contaminant at a concentration `C` in water (or soil, or air). The average daily
dose is compared with a reference dose `RfD`: the hazard quotient.

## Main definitions

* `HazardQuotient.dose`: `C IR EF ED / (BW AT)`.
* `HazardQuotient.hazard`: `dose / RfD`.
* `HazardQuotient.safeConc`: concentration giving a quotient of 1.

## Main statements

* `HazardQuotient.hazard_le_one_iff`: **the quotient is at most 1 exactly when `C ≤ safeConc`**.

## Implementation notes

Screening method; the reference dose and the exposure factors come from the agency of the country.

## Tags

hazard quotient, risk assessment, exposure, reference dose
-/

namespace Englib

namespace HazardQuotient

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Average daily dose (mg/(kg day)): concentration `C` (mg/L), intake `IR` (L/day), frequency
`EF` (days/year), duration `ED` (years), body weight `BW` (kg), averaging time `AT` (days). -/
def dose (C IR EF ED BW AT : K) : K := C * IR * EF * ED / (BW * AT)

/-- Hazard quotient. -/
def hazard (d RfD : K) : K := d / RfD

/-- Concentration giving a quotient of 1. -/
def safeConc (RfD IR EF ED BW AT : K) : K := RfD * BW * AT / (IR * EF * ED)

/-- **At most 1 exactly below the safe concentration.** -/
theorem hazard_le_one_iff {C IR EF ED BW AT RfD : K} (hR : 0 < RfD) (hB : 0 < BW * AT)
    (hI : 0 < IR * EF * ED) :
    hazard (dose C IR EF ED BW AT) RfD ≤ 1 ↔ C ≤ safeConc RfD IR EF ED BW AT := by
  unfold hazard dose safeConc
  rw [div_le_one hR, div_le_iff₀ hB, le_div_iff₀ hI]
  constructor <;> intro h <;> linarith

end HazardQuotient

end Englib
