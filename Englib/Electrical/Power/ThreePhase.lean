/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-phase power

## Main definitions

* `ThreePhase.phase`: value of each phase, a third of a turn apart.

## Main statements

* `ThreePhase.sum_eq_zero`: the three phases sum to zero: **no return wire is needed**.
* `ThreePhase.power_const`: **the power of a balanced load does not vary in time**.
* `ThreePhase.line_sq`: the line voltage is `√3` times the phase voltage.

## Implementation notes

Balanced, perfect sine waves. `x` is the angle `ω t`, `φ` the delay of the current.

## Tags

three-phase, power, alternating current
-/

namespace Englib

namespace ThreePhase

open Real

/-- A third of a turn. -/
noncomputable def third : ℝ := 2 * π / 3

theorem cos_third : cos third = -(1 / 2) := by
  rw [third, show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

theorem sin_third_sq : sin third ^ 2 = 3 / 4 := by
  have := sin_sq_add_cos_sq third
  rw [cos_third] at this
  linarith

/-- Phases `A cos x`, `A cos (x - third)`, `A cos (x + third)`. -/
noncomputable def phase (A x : ℝ) : Fin 3 → ℝ
  | 0 => A * cos x
  | 1 => A * cos (x - third)
  | 2 => A * cos (x + third)

/-- **The three phases sum to zero.** -/
theorem sum_eq_zero (A x : ℝ) : phase A x 0 + phase A x 1 + phase A x 2 = 0 := by
  simp only [phase]
  rw [cos_sub, cos_add, cos_third]
  ring

/-- **The power does not vary in time.** -/
theorem power_const (V I x φ : ℝ) :
    phase V x 0 * phase I (x - φ) 0 + phase V x 1 * phase I (x - φ) 1 +
      phase V x 2 * phase I (x - φ) 2 = 3 / 2 * (V * I * cos φ) := by
  simp only [phase]
  have e1 : cos (x - φ - third) = cos (x - φ) * cos third + sin (x - φ) * sin third := cos_sub _ _
  have e2 : cos (x - φ + third) = cos (x - φ) * cos third - sin (x - φ) * sin third := cos_add _ _
  rw [e1, e2, cos_sub x third, cos_add x third, cos_third]
  have hφ : cos φ = cos x * cos (x - φ) + sin x * sin (x - φ) := by
    rw [← cos_sub, sub_sub_cancel]
  rw [hφ]
  linear_combination 2 * V * I * sin x * sin (x - φ) * sin_third_sq

/-- Squared size of the line voltage `phase 1 - phase 2`: three times that of a phase, a quarter
turn away. -/
theorem line_sq (A x : ℝ) : (phase A x 1 - phase A x 2) ^ 2 = 3 * (A * sin x) ^ 2 := by
  simp only [phase]
  rw [cos_sub, cos_add]
  linear_combination 4 * A ^ 2 * sin x ^ 2 * sin_third_sq

end ThreePhase

end Englib
