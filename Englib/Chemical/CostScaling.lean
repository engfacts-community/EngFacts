/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of a bigger plant (six-tenths rule)

Early cost estimates scale a known plant: `C₂ = C₁ (S₂ / S₁)ⁿ`, with `n` about 0.6 for many process
plants.

## Main definitions

* `CostScaling.sixTenths`: `0.6`.
* `CostScaling.cost`.

## Main statements

* `CostScaling.cost_self`: the same size costs the same.
* `CostScaling.cost_double_le`: **twice the size costs at most twice as much** for `n ≤ 1`
  (economy of scale).
* `CostScaling.cost_mono`: a bigger plant costs more for `n ≥ 0`.

## Implementation notes

A rough rule (accuracy of about ±30 %); escalation to the present year is a separate index.

## Tags

cost estimation, six-tenths rule, economy of scale, plant design
-/

namespace Englib

namespace CostScaling



/-- The usual exponent. -/
def sixTenths : ℚ := 6 / 10

/-- Cost of a plant of size `S₂` from a plant of size `S₁` that cost `C₁`. -/
noncomputable def cost (C₁ S₁ S₂ n : ℝ) : ℝ := C₁ * (S₂ / S₁) ^ n

/-- The same size costs the same. -/
theorem cost_self {C₁ S₁ : ℝ} (h : S₁ ≠ 0) (n : ℝ) : cost C₁ S₁ S₁ n = C₁ := by
  simp [cost, div_self h]

/-- **Twice the size costs at most twice as much.** -/
theorem cost_double_le {C₁ S₁ n : ℝ} (hC : 0 ≤ C₁) (hS : S₁ ≠ 0) (hn : n ≤ 1) :
    cost C₁ S₁ (2 * S₁) n ≤ 2 * C₁ := by
  unfold cost
  rw [mul_div_assoc, div_self hS, mul_one]
  have : (2 : ℝ) ^ n ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
  rw [Real.rpow_one] at this
  nlinarith

/-- A bigger plant costs more. -/
theorem cost_mono {C₁ S₁ S₂ S₂' n : ℝ} (hC : 0 ≤ C₁) (hS : 0 < S₁) (h2 : 0 ≤ S₂) (hn : 0 ≤ n)
    (h : S₂ ≤ S₂') : cost C₁ S₁ S₂ n ≤ cost C₁ S₁ S₂' n :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg h2 hS.le)
    (div_le_div_of_nonneg_right h hS.le) hn) hC

end CostScaling

end Englib
