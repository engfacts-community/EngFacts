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
# When the air is stable

A parcel of dry air lifted by `dz` cools at the dry adiabatic rate `Γd = g / cp`. The air around it
cools at its own lapse rate `Γ`. If the parcel ends colder (denser), it sinks back: stable air, poor
mixing of pollution.

## Main definitions

* `LapseRate.dryAdiabatic`: `g / cp`.

## Main statements

* `LapseRate.stable_iff`: **the lifted parcel is no warmer than the air around it exactly when
  `Γ ≤ Γd`**.

## Implementation notes

Dry air; moist air cools more slowly once it condenses.

## Tags

lapse rate, atmospheric stability, dry adiabatic
-/

namespace Englib

namespace LapseRate

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Dry adiabatic lapse rate (K/m): gravity `g` (m/s²), heat capacity `cp` (J/(kg K)). -/
def dryAdiabatic (g cp : K) : K := g / cp

/-- **The lifted parcel is no warmer than the air around it exactly when `Γ ≤ Γd`.** -/
theorem stable_iff {T₀ Γ Γd dz : K} (hz : 0 < dz) : T₀ - Γd * dz ≤ T₀ - Γ * dz ↔ Γ ≤ Γd := by
  constructor
  · intro h
    exact le_of_mul_le_mul_right (by linarith) hz
  · intro h
    nlinarith

end LapseRate

end Englib
