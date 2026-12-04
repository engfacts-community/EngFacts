/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cleaning soil with microbes

Microbes break down a pollutant at a first-order rate `k`: `C(t) = C₀ e^(-k t)`.

## Main definitions

* `Bioremediation.conc`.
* `Bioremediation.timeTo`: time to reach a target `Ct`, `log(C₀ / Ct) / k`.

## Main statements

* `Bioremediation.conc_timeTo`: **at that time the level is exactly the target**.
* `Bioremediation.conc_anti`: the level only falls.
* `Bioremediation.halfLife`: it halves every `log 2 / k`.

## Implementation notes

First-order decay with a constant rate; temperature, nutrients and oxygen change `k` in the field.

## Tags

bioremediation, first-order decay, half-life
-/

namespace Englib

namespace Bioremediation



/-- Level at time `t`: start `C₀`, rate `k` (1/day). -/
noncomputable def conc (C₀ k t : ℝ) : ℝ := C₀ * Real.exp (-(k * t))

/-- Time to reach the target `Ct`. -/
noncomputable def timeTo (C₀ Ct k : ℝ) : ℝ := Real.log (C₀ / Ct) / k

/-- **At that time the level is the target.** -/
theorem conc_timeTo {C₀ Ct k : ℝ} (h0 : 0 < C₀) (ht : 0 < Ct) (hk : k ≠ 0) :
    conc C₀ k (timeTo C₀ Ct k) = Ct := by
  unfold conc timeTo
  rw [mul_div_cancel₀ _ hk, Real.exp_neg, Real.exp_log (div_pos h0 ht)]
  field_simp

/-- The level only falls. -/
theorem conc_anti {C₀ k t t' : ℝ} (h0 : 0 ≤ C₀) (hk : 0 ≤ k) (h : t ≤ t') :
    conc C₀ k t' ≤ conc C₀ k t := by
  unfold conc
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h0

/-- It halves every `log 2 / k`. -/
theorem halfLife {C₀ k t : ℝ} (hk : k ≠ 0) : conc C₀ k (t + Real.log 2 / k) = conc C₀ k t / 2 := by
  unfold conc
  have e : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [mul_add, mul_div_cancel₀ _ hk, neg_add, Real.exp_add, e]
  ring

end Bioremediation

end Englib
