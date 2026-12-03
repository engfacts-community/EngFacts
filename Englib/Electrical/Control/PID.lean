/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controllers with three actions (PID)

## Main definitions

* `PID.Loop`, `PID.Loop.Check`: exact check that a loop is stable.

## Main statements

* `PID.cubic_stable`: **all solutions die out** when `0 < a`, `0 < c` and `c < a b`
  (Routh, Hurwitz).
* `PID.Loop.stable`: what the check proves, for every plant within the limits.
* `PID.no_error`: at rest, a controller that adds up the error leaves none.

## Implementation notes

Plant: mass, damper and spring. Continuous control, no delay, no limit of the actuator and no noise.
The result is about the roots `s` of the characteristic equation: terms `exp (s t)` with a negative
real part die out.

## Tags

PID, stability, Routh, Hurwitz
-/

namespace Englib

namespace PID

/-- **Stable cubic** (Routh, Hurwitz): every root has a negative real part. -/
theorem cubic_stable {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : c < a * b) {s : ℂ}
    (hs : s ^ 3 + a * s ^ 2 + b * s + c = 0) : s.re < 0 := by
  by_contra hn
  have x0 : 0 ≤ s.re := not_lt.mp hn
  have hb : 0 < b := by
    by_contra hb
    nlinarith [mul_nonneg ha.le (neg_nonneg.mpr (not_lt.mp hb))]
  have r := congrArg Complex.re hs
  have i := congrArg Complex.im hs
  have er : (s ^ 3 + a * s ^ 2 + b * s + c).re =
      s.re ^ 3 - 3 * s.re * s.im ^ 2 + a * (s.re ^ 2 - s.im ^ 2) + b * s.re + c := by
    simp [pow_succ]
    ring
  have ei : (s ^ 3 + a * s ^ 2 + b * s + c).im =
      s.im * (3 * s.re ^ 2 - s.im ^ 2 + 2 * a * s.re + b) := by
    simp [pow_succ]
    ring
  have hr := er.symm.trans r
  have hi := ei.symm.trans i
  rw [Complex.zero_re] at hr
  rw [Complex.zero_im] at hi
  set x := s.re
  set y := s.im
  rcases mul_eq_zero.mp hi with hy | hy
  · rw [hy] at hr
    have : 0 ≤ x ^ 3 + a * x ^ 2 + b * x := by positivity
    linarith
  · have e : y ^ 2 = 3 * x ^ 2 + 2 * a * x + b := by linarith
    rw [e] at hr
    have : 0 ≤ 8 * x ^ 3 + 8 * a * x ^ 2 + 2 * (a ^ 2 + b) * x := by positivity
    linarith

/-- **No error at rest**: when nothing changes any more, neither does the sum of the errors, so the
error is zero. `z'` is the rate of that sum. -/
theorem no_error {K : Type} [Field K] {target y z' : K} (hz : z' = target - y) (rest : z' = 0) :
    y = target := by
  rw [rest] at hz
  linear_combination hz

/-- Loop: plant between limits, and gains. -/
structure Loop where
  /-- Smallest mass. -/
  massLow : ℚ
  /-- Largest mass. -/
  massHigh : ℚ
  /-- Smallest damping of the plant. -/
  damping : ℚ
  /-- Smallest stiffness of the plant. -/
  stiffness : ℚ
  /-- Gain on the error. -/
  kp : ℚ
  /-- Gain on the sum of the error. -/
  ki : ℚ
  /-- Gain on the rate of the error. -/
  kd : ℚ

namespace Loop

variable (c : Loop)

/-- **Exact check.** -/
def Check : Prop :=
  0 < c.massLow ∧ c.massLow ≤ c.massHigh ∧ 0 < c.damping + c.kd ∧ 0 < c.stiffness + c.kp ∧
    0 < c.ki ∧ c.massHigh * c.ki < (c.damping + c.kd) * (c.stiffness + c.kp)

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The loop is stable** for every plant within the limits. -/
theorem stable (h : c.Check) {m d k : ℝ} (hm : (c.massLow : ℝ) ≤ m) (hm' : m ≤ c.massHigh)
    (hd : (c.damping : ℝ) ≤ d) (hk : (c.stiffness : ℝ) ≤ k) {s : ℂ}
    (hs : (m : ℂ) * s ^ 3 + ((d + c.kd : ℝ) : ℂ) * s ^ 2 + ((k + c.kp : ℝ) : ℂ) * s +
      ((c.ki : ℝ) : ℂ) = 0) : s.re < 0 := by
  obtain ⟨m0, -, d0, k0, i0, hh⟩ := h
  have m0' : (0 : ℝ) < m := lt_of_lt_of_le (by exact_mod_cast m0) hm
  have d0' : (0 : ℝ) < c.damping + c.kd := by exact_mod_cast d0
  have k0' : (0 : ℝ) < c.stiffness + c.kp := by exact_mod_cast k0
  have i0' : (0 : ℝ) < c.ki := by exact_mod_cast i0
  have hh' : (c.massHigh : ℝ) * c.ki < (c.damping + c.kd) * (c.stiffness + c.kp) := by
    exact_mod_cast hh
  have key : m * c.ki < (d + c.kd) * (k + c.kp) := by
    refine (mul_le_mul_of_nonneg_right hm' i0'.le).trans_lt (hh'.trans_le ?_)
    exact mul_le_mul (by linarith) (by linarith) k0'.le (by linarith)
  refine cubic_stable (a := (d + c.kd) / m) (b := (k + c.kp) / m) (c := c.ki / m)
    (div_pos (by linarith) m0') (div_pos i0' m0') ?_ ?_
  · rw [div_mul_div_comm, div_lt_div_iff₀ m0' (mul_pos m0' m0')]
    nlinarith
  · have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast m0'.ne'
    refine mul_left_cancel₀ hm0 ?_
    rw [mul_zero, ← hs]
    push_cast
    field_simp

end Loop

end PID

end Englib
