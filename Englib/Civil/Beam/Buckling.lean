/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buckling of columns

## Main definitions

* `Beam.IsBent`: a bent shape in balance under a compression force, pinned at both ends.

## Main statements

* `Beam.IsBent.eq_zero`: **below the Euler load `π² EI / L²` the column stays straight**.
* `Beam.exists_isBent`: at the Euler load a bent shape exists.

## Implementation notes

A perfect elastic column with small deflections, pinned at both ends. Real columns are not
perfect and bend earlier: design uses rules such as those of `EN1993Compression`.

## Tags

buckling, column, Euler load, stability
-/

namespace Englib

namespace Beam

open Real

/-- Shape `v` with slope `s` of a pinned column of length `L` under the compression `P`. -/
structure IsBent (EI P L : ℝ) (v s : ℝ → ℝ) : Prop where
  /-- The slope is the derivative of the shape. -/
  slope : ∀ x, HasDerivAt v (s x) x
  /-- The bending moment is the force times the deflection. -/
  balance : ∀ x, HasDerivAt s (-(P * v x) / EI) x
  /-- Pinned start. -/
  start : v 0 = 0
  /-- Pinned end. -/
  stop : v L = 0

/-- **Below the Euler load the only shape is straight.** -/
theorem IsBent.eq_zero {EI P L : ℝ} {v s : ℝ → ℝ} (h : IsBent EI P L v s) (hE : 0 < EI)
    (hP : 0 < P) (hL : 0 < L) (hlt : P * L ^ 2 < π ^ 2 * EI) (x : ℝ) : v x = 0 := by
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = P / EI :=
    ⟨√(P / EI), sqrt_pos.mpr (div_pos hP hE), sq_sqrt (div_pos hP hE).le⟩
  have hs : ∀ y, HasDerivAt s (-(k ^ 2 * v y)) y := fun y =>
    (h.balance y).congr_deriv (by rw [hk2]; ring)
  have hkx : ∀ y, HasDerivAt (fun y => k * y) k y := fun y => by
    simpa using (hasDerivAt_id y).const_mul k
  have hsin : ∀ y, HasDerivAt (fun y => sin (k * y)) (cos (k * y) * k) y := fun y => (hkx y).sin
  have hcos : ∀ y, HasDerivAt (fun y => cos (k * y)) (-sin (k * y) * k) y := fun y => (hkx y).cos
  have hA : ∀ y, HasDerivAt (fun y => k * (v y * cos (k * y)) - s y * sin (k * y)) 0 y := fun y =>
    ((((h.slope y).mul (hcos y)).const_mul k).sub ((hs y).mul (hsin y))).congr_deriv (by ring)
  have hB : ∀ y, HasDerivAt (fun y => k * (v y * sin (k * y)) + s y * cos (k * y)) 0 y := fun y =>
    ((((h.slope y).mul (hsin y)).const_mul k).add ((hs y).mul (hcos y))).congr_deriv (by ring)
  have cA := fun y => is_const_of_deriv_eq_zero (fun y => (hA y).differentiableAt)
    (fun y => (hA y).deriv) y 0
  have cB := fun y => is_const_of_deriv_eq_zero (fun y => (hB y).differentiableAt)
    (fun y => (hB y).deriv) y 0
  simp only [h.start, mul_zero, sin_zero, cos_zero, mul_one, sub_zero, zero_add] at cA cB
  have key : ∀ y, k * v y = s 0 * sin (k * y) := fun y => by
    have e := sin_sq_add_cos_sq (k * y)
    linear_combination cos (k * y) * cA y + sin (k * y) * cB y - k * v y * e
  have hkL : 0 < k * L := mul_pos hk hL
  have hpi : k * L < π := by
    have h1 : (k * L) ^ 2 < π ^ 2 := by
      rw [mul_pow, hk2, div_mul_eq_mul_div, div_lt_iff₀ hE]
      exact hlt
    exact lt_of_pow_lt_pow_left₀ 2 pi_pos.le h1
  have h0 : s 0 = 0 := by
    have := key L
    rw [h.stop, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (sin_pos_of_pos_of_lt_pi hkL hpi).ne'
  have := key x
  rw [h0, zero_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hk.ne'

/-- At the Euler load a bent shape exists, of any size. -/
theorem exists_isBent {EI P L : ℝ} (hE : 0 < EI) (hL : 0 < L) (hP : P * L ^ 2 = π ^ 2 * EI)
    (a : ℝ) : IsBent EI P L (fun x => a * sin (π / L * x))
      (fun x => a * (cos (π / L * x) * (π / L))) := by
  have hkx : ∀ y, HasDerivAt (fun y => π / L * y) (π / L) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul (π / L)
  have hP' : P = (π / L) ^ 2 * EI := by
    field_simp
    linarith
  refine ⟨fun x => ((hkx x).sin).const_mul a, fun x => ?_, by simp, ?_⟩
  · refine ((((hkx x).cos).mul_const (π / L)).const_mul a).congr_deriv ?_
    rw [hP']
    field_simp
  · simp [div_mul_cancel₀ _ hL.ne']

end Beam

end Englib
