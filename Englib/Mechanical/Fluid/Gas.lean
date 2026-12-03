/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast gas flow

## Main definitions

* `Gas.flux`: flow through a duct, as a function of the Mach number.
* `Gas.IsShock`: balances across a shock wave.

## Main statements

* `Gas.flux_le`: **a duct is choked at the speed of sound**.
* `Gas.IsShock.prandtl`: the two speeds multiply to the square of the critical speed.
* `Gas.IsShock.slower`: **one side is faster than sound, the other slower**.

## Implementation notes

Perfect gas with constant heat ratio `g`, no friction and no heat exchange outside the shock.

## Tags

gas, Mach, choked flow, shock wave
-/

namespace Englib

namespace Gas

/-- Flow per unit area, for the Mach number `M` and fixed conditions at rest (no unit; up to a
constant factor). -/
noncomputable def flux (g M : ℝ) : ℝ :=
  M / ((2 + (g - 1) * M ^ 2) / (g + 1)) ^ ((g + 1) / (2 * (g - 1)))

/-- Flow at the speed of sound. -/
theorem flux_one {g : ℝ} (hg : 1 < g) : flux g 1 = 1 := by
  have : (2 + (g - 1) * 1 ^ 2) / (g + 1) = 1 := by
    rw [div_eq_one_iff_eq (by linarith)]
    ring
  rw [flux, this, Real.one_rpow, div_one]

/-- **A duct is choked at the speed of sound**: no other speed gives more flow. -/
theorem flux_le {g M : ℝ} (hg : 1 < g) (hM : 0 ≤ M) : flux g M ≤ flux g 1 := by
  have hg1 : (0 : ℝ) < g - 1 := by linarith
  have hg2 : (0 : ℝ) < g + 1 := by linarith
  rw [flux_one hg, flux]
  have hb : 0 < (2 + (g - 1) * M ^ 2) / (g + 1) := by positivity
  rw [div_le_one (Real.rpow_pos_of_pos hb _)]
  have am := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / (g + 1)) (w₂ := (g - 1) / (g + 1))
    (p₁ := 1) (p₂ := M ^ 2) (by positivity) (by positivity) zero_le_one (sq_nonneg M)
    (by field_simp; ring)
  rw [Real.one_rpow, one_mul] at am
  have e : 2 / (g + 1) * 1 + (g - 1) / (g + 1) * M ^ 2 = (2 + (g - 1) * M ^ 2) / (g + 1) := by
    ring
  rw [e] at am
  have key := Real.rpow_le_rpow (by positivity) am
    (show 0 ≤ (g + 1) / (2 * (g - 1)) by positivity)
  rwa [← Real.rpow_mul (sq_nonneg M),
    show (g - 1) / (g + 1) * ((g + 1) / (2 * (g - 1))) = 1 / 2 by field_simp,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hM] at key

/-- Density `r`, speed `v` and pressure `p` before (1) and after (2) a shock at rest; `H` is the
energy per unit mass. -/
structure IsShock (g H r₁ v₁ p₁ r₂ v₂ p₂ : ℝ) : Prop where
  /-- Mass. -/
  mass : r₁ * v₁ = r₂ * v₂
  /-- Momentum. -/
  momentum : p₁ + r₁ * v₁ ^ 2 = p₂ + r₂ * v₂ ^ 2
  /-- Energy before. -/
  energy₁ : g / (g - 1) * (p₁ / r₁) + v₁ ^ 2 / 2 = H
  /-- Energy after. -/
  energy₂ : g / (g - 1) * (p₂ / r₂) + v₂ ^ 2 / 2 = H

namespace IsShock

variable {g H r₁ v₁ p₁ r₂ v₂ p₂ : ℝ}

/-- **Prandtl's relation**: the product of the speeds is the square of the critical speed. -/
theorem prandtl (h : IsShock g H r₁ v₁ p₁ r₂ v₂ p₂) (hg : 1 < g) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hv₁ : 0 < v₁) (hne : v₁ ≠ v₂) :
    v₁ * v₂ = 2 * (g - 1) / (g + 1) * H := by
  have hg1 : g - 1 ≠ 0 := by linarith
  have hg2 : g + 1 ≠ 0 := by linarith
  have e1 : g * p₁ = (g - 1) * r₁ * (H - v₁ ^ 2 / 2) := by
    rw [← h.energy₁]
    field_simp
    ring
  have e2 : g * p₂ = (g - 1) * r₂ * (H - v₂ ^ 2 / 2) := by
    rw [← h.energy₂]
    field_simp
    ring
  have e3 : p₁ + r₁ * v₁ * v₁ = p₂ + r₁ * v₁ * v₂ := by
    linear_combination h.momentum - v₂ * h.mass
  have e4 : g * p₂ * v₂ = (g - 1) * (r₁ * v₁) * (H - v₂ ^ 2 / 2) := by
    rw [h.mass]
    linear_combination v₂ * e2
  have k : r₁ * v₁ * (v₁ - v₂) * ((g + 1) * (v₁ * v₂) - 2 * (g - 1) * H) = 0 := by
    linear_combination (-2 * v₁ * v₂) * e1 + (2 * v₁) * e4 + (2 * g * v₁ * v₂) * e3
  have := (mul_eq_zero.mp k).resolve_left (mul_ne_zero (mul_pos hr₁ hv₁).ne' (sub_ne_zero.mpr hne))
  rw [div_mul_eq_mul_div, eq_div_iff hg2]
  linarith

/-- **If the gas arrives above the critical speed, it leaves below it** (squares of speeds). -/
theorem slower (h : IsShock g H r₁ v₁ p₁ r₂ v₂ p₂) (hg : 1 < g) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hv₁ : 0 < v₁) (hne : v₁ ≠ v₂) (hf : 2 * (g - 1) / (g + 1) * H < v₁ ^ 2) :
    v₂ < v₁ ∧ v₂ ^ 2 < 2 * (g - 1) / (g + 1) * H ∧ p₁ < p₂ := by
  have hv₂ : 0 < v₂ := by
    have := h.mass ▸ mul_pos hr₁ hv₁
    exact (pos_iff_pos_of_mul_pos this).mp hr₂
  have hp := h.prandtl hg hr₁ hr₂ hv₁ hne
  rw [← hp] at hf ⊢
  have hlt : v₂ < v₁ := by nlinarith
  refine ⟨hlt, by nlinarith, ?_⟩
  have e : p₂ - p₁ = r₁ * v₁ * (v₁ - v₂) := by
    linear_combination -h.momentum + v₂ * h.mass
  have := mul_pos (mul_pos hr₁ hv₁) (sub_pos.mpr hlt)
  linarith

end IsShock

end Gas

end Englib
