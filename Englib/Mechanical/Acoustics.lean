/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noise levels in decibels

## Main definitions

* `Acoustics.level`: `10 log₁₀ (I / I₀)` for an intensity `I` and a reference `I₀`.

## Main statements

* `Acoustics.level_double`: **two equal sources are `10 log₁₀ 2` dB (about 3 dB) louder**.
* `Acoustics.level_le_add`: adding a source never lowers the level.
* `Acoustics.level_add_le`: two sources are never more than `10 log₁₀ 2` dB above the louder.
* `Acoustics.level_far`: `n` times farther, `20 log₁₀ n` dB quieter (free field).

## Implementation notes

Sources that are not coherent (their intensities add). Free field, point sources.

## Tags

decibel, sound level, noise, inverse square law
-/

namespace Englib

namespace Acoustics

/-- Sound level (dB) of an intensity `I` against a reference `I₀`. -/
noncomputable def level (I₀ I : ℝ) : ℝ := 10 * Real.logb 10 (I / I₀)

/-- **Twice the intensity: `10 log₁₀ 2` dB more.** -/
theorem level_double {I₀ I : ℝ} (h0 : 0 < I₀) (hI : 0 < I) :
    level I₀ (2 * I) = level I₀ I + 10 * Real.logb 10 2 := by
  unfold level
  rw [mul_div_assoc, Real.logb_mul two_ne_zero (div_pos hI h0).ne']
  ring

/-- Adding a source never lowers the level. -/
theorem level_le_add {I₀ I₁ I₂ : ℝ} (h0 : 0 < I₀) (h1 : 0 < I₁) (h2 : 0 ≤ I₂) :
    level I₀ I₁ ≤ level I₀ (I₁ + I₂) := by
  unfold level
  have := Real.logb_le_logb_of_le (b := 10) (by norm_num) (div_pos h1 h0)
    (div_le_div_of_nonneg_right (by linarith : I₁ ≤ I₁ + I₂) h0.le)
  linarith

/-- Two sources are never more than `10 log₁₀ 2` dB above the louder one. -/
theorem level_add_le {I₀ I₁ I₂ : ℝ} (h0 : 0 < I₀) (h1 : 0 < I₁) (h2 : 0 ≤ I₂) (h : I₂ ≤ I₁) :
    level I₀ (I₁ + I₂) ≤ level I₀ I₁ + 10 * Real.logb 10 2 := by
  rw [← level_double h0 h1]
  unfold level
  have := Real.logb_le_logb_of_le (b := 10) (by norm_num) (div_pos (by linarith) h0)
    (div_le_div_of_nonneg_right (by linarith : I₁ + I₂ ≤ 2 * I₁) h0.le)
  linarith

/-- **`n` times farther, `20 log₁₀ n` dB quieter** (intensity falls as `1 / n²`). -/
theorem level_far {I₀ I n : ℝ} (h0 : 0 < I₀) (hI : 0 < I) (hn : 0 < n) :
    level I₀ (I / n ^ 2) = level I₀ I - 20 * Real.logb 10 n := by
  unfold level
  rw [div_right_comm, Real.logb_div (div_pos hI h0).ne' (by positivity), Real.logb_pow]
  push_cast
  ring

end Acoustics

end Englib
