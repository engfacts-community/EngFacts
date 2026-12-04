/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-order process: answer to a step

A process with a gain `G` and a time constant `τ` (a tank, a heater) receives a step `u`:
`y(t) = G u (1 - e^(-t/τ))`.

## Main definitions

* `FirstOrder.step`: the answer.

## Main statements

* `FirstOrder.step_le`: **it never overshoots** the final value `G u`.
* `FirstOrder.step_mono`: it only moves toward it.
* `FirstOrder.step_tau`: **after one time constant, more than 63 % of the change is done**.

## Implementation notes

No dead time; `G u ≥ 0` (the other sign is symmetric).

## Tags

first-order system, time constant, step response, process control
-/

namespace Englib

namespace FirstOrder

/-- Answer at time `t` to a step `u`, gain `G`, time constant `τ`. -/
noncomputable def step (G u τ t : ℝ) : ℝ := G * u * (1 - Real.exp (-(t / τ)))

/-- **It never overshoots.** -/
theorem step_le {G u τ t : ℝ} (h : 0 ≤ G * u) : step G u τ t ≤ G * u := by
  unfold step
  nlinarith [Real.exp_pos (-(t / τ))]

/-- It only moves toward the final value. -/
theorem step_mono {G u τ t t' : ℝ} (h : 0 ≤ G * u) (hτ : 0 < τ) (ht : t ≤ t') :
    step G u τ t ≤ step G u τ t' := by
  unfold step
  have : Real.exp (-(t' / τ)) ≤ Real.exp (-(t / τ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ht hτ.le))
  nlinarith

/-- **After one time constant, more than 63 % of the change is done.** -/
theorem step_tau {G u τ : ℝ} (h : 0 ≤ G * u) (hτ : τ ≠ 0) : 63 / 100 * (G * u) ≤ step G u τ τ := by
  unfold step
  rw [div_self hτ]
  have := Real.exp_neg_one_lt_d9
  norm_num at this
  nlinarith

end FirstOrder

end Englib
