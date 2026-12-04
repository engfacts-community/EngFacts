/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stronger metals with smaller grains (Hall–Petch)

Yield stress `σy = σ₀ + k / √d` for a grain size `d`.

## Main definitions

* `GrainSize.yieldStress`.

## Main statements

* `GrainSize.yieldStress_anti`: **smaller grains, stronger metal**.
* `GrainSize.yieldStress_quarter`: a quarter of the grain size doubles the gain over `σ₀`.

## Implementation notes

Valid for usual grain sizes; for very fine grains (a few nanometres) the trend reverses.

## Tags

Hall–Petch, grain size, yield strength, metals
-/

namespace Englib

namespace GrainSize

/-- Yield stress (MPa): friction stress `σ₀` (MPa), coefficient `k` (MPa √m), grain size `d` (m). -/
noncomputable def yieldStress (σ₀ k d : ℝ) : ℝ := σ₀ + k / Real.sqrt d

/-- **Smaller grains, stronger metal.** -/
theorem yieldStress_anti {σ₀ k d d' : ℝ} (hk : 0 ≤ k) (hd : 0 < d) (h : d ≤ d') :
    yieldStress σ₀ k d' ≤ yieldStress σ₀ k d := by
  unfold yieldStress
  have := div_le_div_of_nonneg_left hk (Real.sqrt_pos.2 hd) (Real.sqrt_le_sqrt h)
  linarith

/-- A quarter of the grain size doubles the gain over `σ₀`. -/
theorem yieldStress_quarter {σ₀ k d : ℝ} (hd : 0 ≤ d) :
    yieldStress σ₀ k (d / 4) - σ₀ = 2 * (yieldStress σ₀ k d - σ₀) := by
  unfold yieldStress
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hd, h4]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg d) with h | h
  · rw [← h]
    simp
  · field_simp
    ring

end GrainSize

end Englib
