/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoke from a chimney (Gaussian plume)

Ground-level concentration on the axis of a plume, with reflection at the ground:
`C = Q / (π u σy σz) · exp(-H² / (2 σz²))`.

## Main definitions

* `Plume.ground`: concentration (g/m³).

## Main statements

* `Plume.ground_anti`: **a taller effective stack gives less pollution on the ground**.
* `Plume.ground_wind`: `n` times the wind, `n` times less.
* `Plume.ground_le`: never above `Q / (π u σy σz)`.

## Implementation notes

The spreads `σy`, `σz` at the distance of interest come from stability classes or a model; they are
inputs. Flat ground, steady wind.

## Tags

Gaussian plume, air pollution, dispersion, stack height
-/

namespace Englib

namespace Plume

/-- Ground-level concentration on the axis (g/m³): emission `Q` (g/s), wind `u` (m/s), spreads `σy`,
`σz` (m), effective stack height `H` (m). -/
noncomputable def ground (Q u σy σz H : ℝ) : ℝ :=
  Q / (Real.pi * u * σy * σz) * Real.exp (-(H ^ 2 / (2 * σz ^ 2)))

/-- **A taller effective stack gives less pollution on the ground.** -/
theorem ground_anti {Q u σy σz H H' : ℝ} (hQ : 0 ≤ Q) (hu : 0 < u) (hy : 0 < σy) (hz : 0 < σz)
    (hH : 0 ≤ H) (h : H ≤ H') : ground Q u σy σz H' ≤ ground Q u σy σz H := by
  unfold ground
  have hc : 0 ≤ Q / (Real.pi * u * σy * σz) := div_nonneg hQ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hH h 2) (by positivity)

/-- `n` times the wind, `n` times less. -/
theorem ground_wind (Q u σy σz H n : ℝ) : ground Q (n * u) σy σz H = ground Q u σy σz H / n := by
  unfold ground
  rw [show Real.pi * (n * u) * σy * σz = n * (Real.pi * u * σy * σz) by ring, ← div_div]
  ring

/-- Never above `Q / (π u σy σz)`. -/
theorem ground_le {Q u σy σz H : ℝ} (hQ : 0 ≤ Q) (hu : 0 < u) (hy : 0 < σy) (hz : 0 < σz) :
    ground Q u σy σz H ≤ Q / (Real.pi * u * σy * σz) := by
  unfold ground
  have hc : 0 ≤ Q / (Real.pi * u * σy * σz) := div_nonneg hQ (by positivity)
  have : Real.exp (-(H ^ 2 / (2 * σz ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  nlinarith

end Plume

end Englib
