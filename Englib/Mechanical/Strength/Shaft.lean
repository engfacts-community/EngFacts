/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torsion of round shafts

## Main definitions

* `Strength.polar`: polar moment of a full round section.
* `Strength.torsionStress`: shear stress at a distance from the axis.

## Main statements

* `Strength.torsion_balance`: **the stresses balance the torque**.
* `Strength.torsionStress_le`: the largest stress is at the surface.
* `Strength.power_eq`: power of a shaft.

## Implementation notes

Elastic round shaft. Keyways, steps, bending and vibration are not covered.

## Tags

shaft, torsion, shear stress
-/

namespace Englib

namespace Strength

open Real

/-- Polar moment of a round section of radius `R`. -/
noncomputable def polar (R : ℝ) : ℝ := π * R ^ 4 / 2

/-- Shear stress at the distance `r` from the axis, for the torque `T`. -/
noncomputable def torsionStress (T R r : ℝ) : ℝ := T * r / polar R

theorem polar_pos {R : ℝ} (hR : 0 < R) : 0 < polar R := by
  have := pi_pos
  unfold polar
  positivity

/-- **The stresses balance the torque**: sum over rings of radius `r`. -/
theorem torsion_balance (T : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, torsionStress T R r * r * (2 * π * r) = T := by
  have e : ∀ r, torsionStress T R r * r * (2 * π * r) = 2 * π * T / polar R * r ^ 3 := fun r => by
    unfold torsionStress
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hp := pi_pos.ne'
  have hR' := hR.ne'
  unfold polar
  field_simp
  push_cast
  ring

/-- **The surface governs.** -/
theorem torsionStress_le {T R r : ℝ} (hT : 0 ≤ T) (hR : 0 < R) (hr : r ≤ R) :
    torsionStress T R r ≤ torsionStress T R R :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hT) (polar_pos hR).le

/-- Stress at the surface. -/
theorem torsionStress_surface (T : ℝ) {R : ℝ} (hR : 0 < R) :
    torsionStress T R R = 2 * T / (π * R ^ 3) := by
  have hp := pi_pos.ne'
  have hR' := hR.ne'
  unfold torsionStress polar
  field_simp

/-- Power at `n` turns per second, if the torque turns by `2 π n` each second. -/
theorem power_eq {P T n ω : ℝ} (hP : P = T * ω) (hω : ω = 2 * π * n) : P = 2 * π * n * T := by
  rw [hP, hω]
  ring

end Strength

end Englib
