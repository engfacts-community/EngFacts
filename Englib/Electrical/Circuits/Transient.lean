/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switching a circuit on or off

## Main definitions

* `Transient.FirstOrder`: charging of a capacitor, or current in a coil.
* `Transient.SeriesRLC`: resistance, coil and capacitor in a loop, without source.

## Main statements

* `Transient.FirstOrder.eq`: exponential approach to the final value.
* `Transient.FirstOrder.abs_sub_le`: **never farther from the final value than at the start**.
* `Transient.FirstOrder.settled`: time after which the distance is small, without exponentials.
* `Transient.rc`, `Transient.rl`: the two usual circuits.
* `Transient.SeriesRLC.energy_antitone`: the stored energy never grows.

## Implementation notes

Constant values; equations are written on the whole time line, used from the start on.

## Tags

transient, RC circuit, RL circuit, RLC circuit, time constant
-/

namespace Englib

namespace Transient

/-- A quantity `y` that approaches `Y` with the time constant `τ`. -/
def FirstOrder (τ Y : ℝ) (y : ℝ → ℝ) : Prop := ∀ t, HasDerivAt y ((Y - y t) / τ) t

/-- **Capacitor `c` charged by the voltage `E` through the resistance `R`**: the current
`(E - v) / R` equals `c dv/dt`. -/
theorem rc {E R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) {v v' : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (v' t) t)
    (h : ∀ t, c * v' t = (E - v t) / R) : FirstOrder (R * c) E v := fun t => by
  refine (hv t).congr_deriv ?_
  have := h t
  field_simp at this ⊢
  linarith

/-- **Coil `L` fed by the voltage `E` through the resistance `R`**: `E = R i + L di/dt`. -/
theorem rl {E R L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) {i i' : ℝ → ℝ} (hi : ∀ t, HasDerivAt i (i' t) t)
    (h : ∀ t, E = R * i t + L * i' t) : FirstOrder (L / R) (E / R) i := fun t => by
  refine (hi t).congr_deriv ?_
  have := h t
  field_simp
  linarith

namespace FirstOrder

variable {τ Y : ℝ} {y : ℝ → ℝ}

/-- Exponential approach. -/
theorem eq (h : FirstOrder τ Y y) (t : ℝ) : y t = Y + (y 0 - Y) * Real.exp (-(t / τ)) := by
  have hl : ∀ t, HasDerivAt (fun t => t / τ) (1 / τ) t := fun t => (hasDerivAt_id' t).div_const τ
  have hd : ∀ t, HasDerivAt (fun t => (y t - Y) * Real.exp (t / τ)) 0 t := fun t =>
    (((h t).sub_const Y).mul (hl t).exp).congr_deriv (by ring)
  have k : (y t - Y) * Real.exp (t / τ) = (y 0 - Y) * Real.exp (0 / τ) :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  rw [zero_div, Real.exp_zero, mul_one] at k
  rw [← k, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  ring

/-- Such a quantity exists, from any start. -/
theorem exists_of_start (τ Y y₀ : ℝ) : ∃ y, FirstOrder τ Y y ∧ y 0 = y₀ := by
  refine ⟨fun t => Y + (y₀ - Y) * Real.exp (-(t / τ)), fun t => ?_, by simp⟩
  have hl : HasDerivAt (fun t => -(t / τ)) (-(1 / τ)) t := ((hasDerivAt_id' t).div_const τ).neg
  exact ((hl.exp.const_mul (y₀ - Y)).const_add Y).congr_deriv (by ring)

/-- **Never farther from the final value than at the start.** -/
theorem abs_sub_le (h : FirstOrder τ Y y) (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    |y t - Y| ≤ |y 0 - Y| := by
  rw [h.eq t, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hτ.le)))

/-- **Settling time** by a formula without exponentials (safe, not the shortest). -/
theorem settled (h : FirstOrder τ Y y) (hτ : 0 < τ) {δ t : ℝ} (ht : 0 ≤ t)
    (hlong : τ * |y 0 - Y| ≤ δ * (τ + t)) : |y t - Y| ≤ δ := by
  rw [h.eq t, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 : (τ + t) / τ ≤ Real.exp (t / τ) := by
    have := Real.add_one_le_exp (t / τ)
    rwa [show (τ + t) / τ = t / τ + 1 by field_simp; ring]
  have hs : 0 < τ + t := by linarith
  have hδ : 0 ≤ δ := by
    by_contra hn
    have a := mul_neg_of_neg_of_pos (not_le.mp hn) hs
    have b := mul_nonneg hτ.le (abs_nonneg (y 0 - Y))
    linarith
  have h2 : |y 0 - Y| ≤ δ * ((τ + t) / τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hτ]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hδ)

end FirstOrder

/-- Resistance `R`, coil `L` and capacitor `c` in a loop: current `i`, capacitor voltage `v`. -/
structure SeriesRLC (R L c : ℝ) (i v : ℝ → ℝ) : Prop where
  /-- The voltages sum to zero. -/
  current : ∀ t, HasDerivAt i (-(R * i t + v t) / L) t
  /-- The current charges the capacitor. -/
  voltage : ∀ t, HasDerivAt v (i t / c) t

namespace SeriesRLC

variable {R L c : ℝ} {i v : ℝ → ℝ}

/-- Energy stored in the coil and the capacitor. -/
noncomputable def energy (L c : ℝ) (i v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L * i t ^ 2 + c * v t ^ 2) / 2

/-- The energy is lost as heat in the resistance. -/
theorem hasDerivAt_energy (h : SeriesRLC R L c i v) (hL : L ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (energy L c i v) (-(R * i t ^ 2)) t :=
  (((((h.current t).pow 2).const_mul L).add (((h.voltage t).pow 2).const_mul c)).div_const
    2).congr_deriv (by push_cast; field_simp; ring)

/-- **The stored energy never grows.** -/
theorem energy_antitone (h : SeriesRLC R L c i v) (hR : 0 ≤ R) (hL : L ≠ 0) (hc : c ≠ 0) :
    Antitone (energy L c i v) :=
  antitone_of_deriv_nonpos (fun t => (h.hasDerivAt_energy hL hc t).differentiableAt) fun t => by
    rw [(h.hasDerivAt_energy hL hc t).deriv]
    exact neg_nonpos.mpr (mul_nonneg hR (sq_nonneg _))

end SeriesRLC

end Transient

end Englib
