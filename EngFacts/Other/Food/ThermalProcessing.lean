/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thermal processing of food: D, z and F values

**Not a process authority's approval.** Commercial sterilisation must be
established and validated by qualified people under the applicable
regulations; this module states properties of the textbook model only.

Heat kills microorganisms with first-order kinetics: holding for `t` at a
temperature where the decimal reduction time is `D` leaves
`N = N₀ · 10^{−t/D}` survivors. `D` depends on temperature through the
`z` value, `D(T) = D_ref · 10^{(T_ref − T)/z}`. A process with stages
`(tᵢ, Tᵢ)` has the **lethality** (F value)
`F = Σᵢ tᵢ · 10^{(Tᵢ − T_ref)/z}`, its equivalent time at `T_ref`.

## Main definitions

* `Thermal.dValue`, `Thermal.lethality`, `Thermal.logReduction`.

## Main statements

* `Thermal.logReduction_eq`: the decimal reductions of the stages add up to
  `F / D_ref`: lethality is what counts.
* `Thermal.survivors_eq`: survivors after the stages are
  `N₀ · 10^{−F / D_ref}`.
* `Thermal.survivors_le`: if `F ≥ n D_ref` (for example the "12 D" botulinum
  cook, `n = 12`), at most `N₀ · 10^{−n}` survive.

## Implementation notes

Temperatures are those of the cold spot, held constant during each stage;
heating and cooling lags, non-log-linear survival curves and heat
penetration are not covered.

## References

* [P. J. Fellows, *Food Processing Technology*][fellows2017]

## Tags

food engineering, thermal processing, sterilisation, D value, z value,
F value, lethality
-/

open Finset

namespace EngFacts

namespace Thermal

/-- Decimal reduction time at temperature `T`: `D_ref · 10^{(T_ref − T)/z}`. -/
noncomputable def dValue (Dref Tref z T : ℝ) : ℝ := Dref * (10 : ℝ) ^ ((Tref - T) / z)

variable {ι : Type} [Fintype ι]

/-- Lethality (F value) of the stages `(t i, T i)`: equivalent time at `T_ref`. -/
noncomputable def lethality (Tref z : ℝ) (t T : ι → ℝ) : ℝ :=
  ∑ i, t i * (10 : ℝ) ^ ((T i - Tref) / z)

/-- Total number of decimal reductions `Σᵢ tᵢ / D(Tᵢ)`. -/
noncomputable def logReduction (Dref Tref z : ℝ) (t T : ι → ℝ) : ℝ :=
  ∑ i, t i / dValue Dref Tref z (T i)

/-- **Decimal reductions add up to `F / D_ref`.** -/
theorem logReduction_eq {Dref : ℝ} (hD : 0 < Dref) (Tref z : ℝ) (t T : ι → ℝ) :
    logReduction Dref Tref z t T = lethality Tref z t T / Dref := by
  unfold logReduction lethality dValue
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (10 : ℝ) ^ ((T i - Tref) / z) = ((10 : ℝ) ^ ((Tref - T i) / z))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  rw [h]
  have : (0 : ℝ) < (10 : ℝ) ^ ((Tref - T i) / z) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp

/-- **Survivors** after the stages: `N₀ Πᵢ 10^{−tᵢ/D(Tᵢ)} = N₀ · 10^{−F/D_ref}`. -/
theorem survivors_eq {Dref : ℝ} (hD : 0 < Dref) (Tref z N₀ : ℝ) (t T : ι → ℝ) :
    N₀ * ∏ i, (10 : ℝ) ^ (-(t i / dValue Dref Tref z (T i))) =
      N₀ * (10 : ℝ) ^ (-(lethality Tref z t T / Dref)) := by
  rw [← Real.rpow_sum_of_pos (by norm_num), Finset.sum_neg_distrib, ← logReduction_eq hD]
  rfl

/-- **`n`-D process**: if `F ≥ n D_ref`, at most `N₀ · 10^{−n}` survive. -/
theorem survivors_le {Dref : ℝ} (hD : 0 < Dref) (Tref z N₀ n : ℝ) (hN : 0 ≤ N₀) (t T : ι → ℝ)
    (hF : n * Dref ≤ lethality Tref z t T) :
    N₀ * ∏ i, (10 : ℝ) ^ (-(t i / dValue Dref Tref z (T i))) ≤ N₀ * (10 : ℝ) ^ (-n) := by
  rw [survivors_eq hD]
  apply mul_le_mul_of_nonneg_left _ hN
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : n ≤ lethality Tref z t T / Dref := by rwa [le_div_iff₀ hD]
  linarith

end Thermal

end EngFacts
