/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grain in a silo

## Main definitions

* `Silo.IsFilled`: pressure in grain, with friction on the walls.

## Main statements

* `Silo.IsFilled.eq`: **pressure at each depth** (Janssen).
* `Silo.IsFilled.le`: **it never goes beyond a limit**, however deep.

## Implementation notes

Still grain, the same at each depth. **Emptying a silo can give much larger pressures.**

## Tags

silo, grain, Janssen
-/

namespace Englib

namespace Silo

/-- Pressure `p` at the depth `z`: weight `w` per volume, friction of the walls `k`. -/
structure IsFilled (w k : ℝ) (p : ℝ → ℝ) : Prop where
  /-- Balance of a slice. -/
  balance : ∀ z, HasDerivAt p (w - k * p z) z
  /-- Nothing on top. -/
  top : p 0 = 0

namespace IsFilled

variable {w k : ℝ} {p : ℝ → ℝ}

/-- **Pressure at each depth.** -/
theorem eq (h : IsFilled w k p) (hk : k ≠ 0) (z : ℝ) : p z = w / k * (1 - Real.exp (-(k * z))) := by
  have hd (z : ℝ) : HasDerivAt (fun z => (p z - w / k) * Real.exp (k * z)) 0 z := by
    have e := ((h.balance z).sub_const (w / k)).fun_mul (((hasDerivAt_id' z).const_mul k).exp)
    convert e using 1
    field_simp
    ring
  have c : (p z - w / k) * Real.exp (k * z) = (p 0 - w / k) * Real.exp (k * 0) :=
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) z 0
  rw [h.top, mul_zero, Real.exp_zero, mul_one, zero_sub] at c
  have e : Real.exp (k * z) * Real.exp (-(k * z)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp (-(k * z)) * c - (p z - w / k) * e

/-- **It never goes beyond a limit**, however deep. -/
theorem le (h : IsFilled w k p) (hw : 0 ≤ w) (hk : 0 < k) (z : ℝ) : p z ≤ w / k := by
  rw [h.eq hk.ne']
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-(k * z))])

end IsFilled

end Silo

end Englib
