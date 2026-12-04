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
# Efficiency of a solar cell

## Main definitions

* `SolarCell.fillFactor`: `Pmax / (Voc Isc)`.
* `SolarCell.efficiency`: `Pmax / (G A)` for an irradiance `G` and an area `A`.

## Main statements

* `SolarCell.efficiency_eq`: **efficiency = fill factor × `Voc Isc / (G A)`**.
* `SolarCell.fillFactor_le_one`: the fill factor is at most 1, because the power at any point is at
  most `Voc Isc`.

## Implementation notes

Test conditions (irradiance, temperature) are those of the datasheet.

## Tags

solar cell, fill factor, efficiency, photovoltaic devices
-/

namespace Englib

namespace SolarCell

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Fill factor: maximum power `Pmax` (W), open-circuit voltage `Voc` (V), short-circuit current
`Isc` (A). -/
def fillFactor (Pmax Voc Isc : K) : K := Pmax / (Voc * Isc)

/-- Efficiency for an irradiance `G` (W/m²) and an area `A` (m²). -/
def efficiency (Pmax G A : K) : K := Pmax / (G * A)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Efficiency = fill factor × `Voc Isc / (G A)`.** -/
theorem efficiency_eq {Pmax Voc Isc G A : K} (hV : Voc ≠ 0) (hI : Isc ≠ 0) :
    efficiency Pmax G A = fillFactor Pmax Voc Isc * (Voc * Isc) / (G * A) := by
  unfold efficiency fillFactor
  field_simp

/-- The fill factor is at most 1. -/
theorem fillFactor_le_one {Pmax Voc Isc : K} (h0 : 0 < Voc * Isc) (h : Pmax ≤ Voc * Isc) :
    fillFactor Pmax Voc Isc ≤ 1 := by
  unfold fillFactor
  rwa [div_le_one h0]

end SolarCell

end Englib
