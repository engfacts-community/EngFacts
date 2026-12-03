/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-sections and bending stress

## Main definitions

* `Beam.bendingStress`: the stress at a height `y` above the axis.
* `Beam.rectInertia`: second moment of area of a rectangle.

## Main statements

* `Beam.rect_second_moment`: the integral of `b y²` is `b h³ / 12`.
* `Beam.rect_stress_moment`: **the stresses balance exactly the bending moment**.
* `Beam.rect_stress_force`: and give no axial force.
* `Beam.abs_bendingStress_le`: the largest stress is at the farthest fibre.
* `Beam.parallel_axis`: second moment about a shifted axis.

## Implementation notes

Elastic stress, linear over the height. Yielding, shear stress, holes and local buckling
of thin parts are not covered.

## Tags

cross-section, second moment of area, bending stress, parallel axis theorem
-/

namespace Englib

namespace Beam

/-- Stress at height `y`, for a moment `M` and second moment of area `I`. -/
noncomputable def bendingStress (M I y : ℝ) : ℝ := M * y / I

/-- Second moment of area of a rectangle of width `b` and height `h`. -/
noncomputable def rectInertia (b h : ℝ) : ℝ := b * h ^ 3 / 12

/-- The integral of `b y²` over the height. -/
theorem rect_second_moment (b h : ℝ) :
    ∫ y in (-(h / 2))..(h / 2), b * y ^ 2 = rectInertia b h := by
  rw [intervalIntegral.integral_const_mul, integral_pow, rectInertia]
  push_cast
  ring

/-- **The stresses balance the bending moment.** -/
theorem rect_stress_moment {M b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) :
    ∫ y in (-(h / 2))..(h / 2), bendingStress M (rectInertia b h) y * y * b = M := by
  have e : ∀ y, bendingStress M (rectInertia b h) y * y * b =
      M / rectInertia b h * (b * y ^ 2) := fun y => by unfold bendingStress; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, rect_second_moment, div_mul_cancel₀]
  unfold rectInertia
  positivity

/-- The stresses give no axial force. -/
theorem rect_stress_force (M I b h : ℝ) :
    ∫ y in (-(h / 2))..(h / 2), bendingStress M I y * b = 0 := by
  have e : ∀ y, bendingStress M I y * b = M / I * b * y ^ 1 := fun y => by
    unfold bendingStress; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

/-- **The farthest fibre governs.** -/
theorem abs_bendingStress_le {M I y c m : ℝ} (hI : 0 < I) (hy : |y| ≤ c) (hM : |M| ≤ m) :
    |bendingStress M I y| ≤ m * c / I := by
  unfold bendingStress
  rw [abs_div, abs_mul, abs_of_pos hI]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hM hy (abs_nonneg _) ((abs_nonneg _).trans hM)) hI.le

/-- Parts with areas `A i` at heights `y i` from the common centroid: moving the axis by
`d` adds the total area times `d²`. -/
theorem parallel_axis {ι : Type} (t : Finset ι) (A y : ι → ℝ) (d : ℝ)
    (hc : ∑ i ∈ t, A i * y i = 0) :
    ∑ i ∈ t, A i * (y i + d) ^ 2 = ∑ i ∈ t, A i * y i ^ 2 + (∑ i ∈ t, A i) * d ^ 2 := by
  have e : ∀ i, A i * (y i + d) ^ 2 = A i * y i ^ 2 + A i * y i * (2 * d) + A i * d ^ 2 :=
    fun i => by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hc]
  ring

end Beam

end Englib
