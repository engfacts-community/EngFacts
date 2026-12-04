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
# Capacitors and coils

## Main definitions

* `Electromagnetics.plate`: parallel-plate capacitor `ε A / d`.
* `Electromagnetics.series`: two capacitors in series.
* `Electromagnetics.solenoid`: long coil `μ N² A / l`.
* `Electromagnetics.energy`: stored energy `L I² / 2` (also `C V² / 2`).

## Main statements

* `Electromagnetics.series_le_left`: **two capacitors in series hold less than either**.
* `Electromagnetics.solenoid_turns`: `n` times the turns, `n²` times the inductance.
* `Electromagnetics.plate_gap`: half the gap, twice the capacitance.

## Implementation notes

Edge effects of the plates and the ends of the coil are neglected; materials are linear.

## Tags

capacitance, inductance, energy
-/

namespace Englib

namespace Electromagnetics

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Parallel-plate capacitor (F): permittivity `ε` (F/m), area `A` (m²), gap `d` (m). -/
def plate (ε A d : K) : K := ε * A / d

/-- Two capacitors in series. -/
def series (C₁ C₂ : K) : K := C₁ * C₂ / (C₁ + C₂)

/-- Long coil (H): permeability `μ` (H/m), turns `N`, area `A` (m²), length `l` (m). -/
def solenoid (μ N A l : K) : K := μ * N ^ 2 * A / l

/-- Stored energy (J) of a coil `L` with current `I`, or of a capacitor `C` with voltage `V`. -/
def energy (L I : K) : K := L * I ^ 2 / 2

/-- **Two capacitors in series hold less than either.** -/
theorem series_le_left {C₁ C₂ : K} (h1 : 0 < C₁) (h2 : 0 < C₂) : series C₁ C₂ ≤ C₁ := by
  unfold series
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `n` times the turns, `n²` times the inductance. -/
theorem solenoid_turns (μ N A l n : K) :
    solenoid μ (n * N) A l = n ^ 2 * solenoid μ N A l := by
  unfold solenoid
  ring

/-- Half the gap, twice the capacitance. -/
theorem plate_gap (ε A d : K) : plate ε A (d / 2) = 2 * plate ε A d := by
  unfold plate
  ring

/-- Twice the current, four times the energy. -/
theorem energy_double (L I : K) : energy L (2 * I) = 4 * energy L I := by
  unfold energy
  ring

end Electromagnetics

end Englib
