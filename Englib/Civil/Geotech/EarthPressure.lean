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
# Soil: slopes, earth pressure, retaining walls

## Main definitions

* `Geotech.ka`: active pressure coefficient of Rankine.
* `Geotech.Wall`; `Geotech.Wall.Check`: exact check against sliding and overturning.

## Main statements

* `Geotech.coulomb_iff`: the friction law, as a ratio of the two stresses.
* `Geotech.thrust_eq`, `thrust_moment`: force `ka γ H² / 2`, acting at a third of the height.
* `Geotech.dry_slope`: **a dry slope of sand is stable up to its friction angle**.
* `Geotech.Wall.no_sliding`, `no_overturning`: what the check proves.

## Implementation notes

Dry soil without cohesion, vertical wall without friction, flat ground. Water, earthquakes, bearing
capacity and settlement are not covered. Soil data are evidence, and they vary a lot on site.

## Tags

soil, retaining wall, Rankine, earth pressure, slope
-/

namespace Englib

namespace Geotech

/-- Rankine's active coefficient, from the sine of the friction angle. -/
noncomputable def ka (s : ℝ) : ℝ := (1 - s) / (1 + s)

/-- **Friction law**: the difference of the two stresses is at most the sum times the sine of
the friction angle, exactly when the smaller is at least `ka` times the larger. -/
theorem coulomb_iff {s big small : ℝ} (hs : 0 ≤ s) :
    big - small ≤ (big + small) * s ↔ ka s * big ≤ small := by
  have h : 0 < 1 + s := by linarith
  unfold ka
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  constructor <;> intro <;> linarith

/-- Thrust on a wall of height `H`: the pressure is `k γ z` at the depth `z`. -/
theorem thrust_eq (k γ H : ℝ) : ∫ z in (0 : ℝ)..H, k * γ * z = k * γ * H ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Its moment about the base: **it acts at a third of the height**. -/
theorem thrust_moment (k γ H : ℝ) :
    ∫ z in (0 : ℝ)..H, k * γ * z * (H - z) = k * γ * H ^ 2 / 2 * (H / 3) := by
  have e : ∀ z : ℝ, k * γ * z * (H - z) = k * γ * H * z ^ 1 - k * γ * z ^ 2 := fun z => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  push_cast
  ring

/-- **Dry sand slope**: weight `W` on a plane with slope `tan β = b` and friction `tan φ = f`.
The part along the slope is at most the friction, exactly when `b ≤ f`. -/
theorem dry_slope {W cosβ b f : ℝ} (hW : 0 < W) (hc : 0 < cosβ) :
    W * (cosβ * b) ≤ W * cosβ * f ↔ b ≤ f := by
  rw [← mul_assoc]
  exact mul_le_mul_iff_of_pos_left (mul_pos hW hc)

/-- A retaining wall, for one unit of length. -/
structure Wall where
  /-- Largest pressure coefficient. -/
  k : ℚ
  /-- Weight of the soil per unit volume. -/
  soil : ℚ
  /-- Height. -/
  height : ℚ
  /-- Weight of the wall. -/
  weight : ℚ
  /-- Distance from the toe to the line of the weight. -/
  arm : ℚ
  /-- Friction coefficient under the base. -/
  friction : ℚ
  /-- Required safety factor, chosen by the user. -/
  factor : ℚ

namespace Wall

variable (w : Wall)

/-- Thrust of the soil. -/
def thrust : ℚ := w.k * w.soil * w.height ^ 2 / 2

/-- **Exact check** against sliding and overturning. -/
def Check : Prop :=
  (0 ≤ w.soil ∧ 0 ≤ w.height ∧ 1 ≤ w.factor) ∧
    w.factor * w.thrust ≤ w.friction * w.weight ∧
    w.factor * (w.thrust * (w.height / 3)) ≤ w.weight * w.arm

instance decidableCheck : Decidable w.Check := by unfold Check; infer_instance

variable {w}

/-- Any real coefficient up to the stated one gives at most the stated thrust. -/
private theorem thrust_le (h : w.Check) {k : ℚ} (hk0 : 0 ≤ k) (hk : k ≤ w.k) :
    0 ≤ k * w.soil * w.height ^ 2 / 2 ∧
      k * w.soil * w.height ^ 2 / 2 ≤ w.factor * w.thrust := by
  obtain ⟨⟨h1, -, h3⟩, -⟩ := h
  have hp : 0 ≤ w.soil * w.height ^ 2 := mul_nonneg h1 (sq_nonneg _)
  have a := mul_le_mul_of_nonneg_right hk hp
  have b := mul_nonneg hk0 hp
  have c := mul_le_mul_of_nonneg_right h3 (b.trans a)
  unfold thrust
  constructor <;> linarith

/-- **The wall does not slide.** -/
theorem no_sliding (h : w.Check) {k : ℚ} (hk0 : 0 ≤ k) (hk : k ≤ w.k) :
    k * w.soil * w.height ^ 2 / 2 ≤ w.friction * w.weight :=
  (thrust_le h hk0 hk).2.trans h.2.1

/-- **The wall does not overturn** about its toe. -/
theorem no_overturning (h : w.Check) {k : ℚ} (hk0 : 0 ≤ k) (hk : k ≤ w.k) :
    k * w.soil * w.height ^ 2 / 2 * (w.height / 3) ≤ w.weight * w.arm := by
  have a := mul_le_mul_of_nonneg_right (thrust_le h hk0 hk).2
    (div_nonneg h.1.2.1 (by norm_num : (0 : ℚ) ≤ 3))
  have b := h.2.2
  linarith

end Wall

end Geotech

end Englib
