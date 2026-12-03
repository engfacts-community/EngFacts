/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cooling fins, insulation and radiation

## Main definitions

* `Conduction.IsFin`: cooling fin, insulated at its tip.
* `Conduction.IsShielded`: heat radiated through shields.

## Main statements

* `Conduction.IsFin.eq`: **temperature along the fin**; `heat`: heat it removes.
* `Conduction.insulation_le`: **a thin pipe can lose more heat with insulation**: the worst radius.
* `Conduction.IsShielded.heat`: heat through `n` shields.

## Implementation notes

One-dimensional, steady, constant properties. Shields have the same emissivity as the walls.

## Tags

fin, insulation, critical radius, radiation shield
-/

namespace Englib

namespace Conduction

/-- Temperature `y` above the surroundings and its slope `s` along a fin of length `L`; `m²` is
heat transfer × perimeter / (conductivity × area). -/
structure IsFin (m L Y : ℝ) (y s : ℝ → ℝ) : Prop where
  /-- Slope. -/
  slope : ∀ x, HasDerivAt y (s x) x
  /-- Heat balance of a slice. -/
  balance : ∀ x, HasDerivAt s (m ^ 2 * y x) x
  /-- Base. -/
  base : y 0 = Y
  /-- Insulated tip. -/
  tip : s L = 0

namespace IsFin

variable {m L Y : ℝ} {y s : ℝ → ℝ}

/-- Two combinations of temperature and slope are pure exponentials. -/
theorem exp_eq (h : IsFin m L Y y s) {k : ℝ} (hk : k ^ 2 = m ^ 2) (x : ℝ) :
    (s x + k * y x) * Real.exp (-(k * x)) = (s L + k * y L) * Real.exp (-(k * L)) := by
  have hd (x : ℝ) : HasDerivAt (fun x => (s x + k * y x) * Real.exp (-(k * x))) 0 x := by
    have e := ((h.balance x).fun_add ((h.slope x).const_mul k)).fun_mul
      (((hasDerivAt_id' x).const_mul k).fun_neg.exp)
    convert e using 1
    rw [← hk]
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x L

/-- **Temperature along the fin.** -/
theorem eq (h : IsFin m L Y y s) (hm : m ≠ 0) (x : ℝ) :
    y x = Y * Real.cosh (m * (L - x)) / Real.cosh (m * L) := by
  have key (x : ℝ) : y x = y L * Real.cosh (m * (L - x)) := by
    have a := h.exp_eq (k := m) rfl x
    have b := h.exp_eq (k := -m) (by ring) x
    rw [h.tip] at a b
    have a' : s x + m * y x = m * y L * Real.exp (-(m * (L - x))) := by
      have : Real.exp (-(m * (L - x))) = Real.exp (-(m * L)) * Real.exp (m * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [this]
      have hx : Real.exp (-(m * x)) * Real.exp (m * x) = 1 := by rw [← Real.exp_add]; simp
      linear_combination Real.exp (m * x) * a - (s x + m * y x) * hx
    have b' : s x - m * y x = -(m * y L * Real.exp (m * (L - x))) := by
      have : Real.exp (m * (L - x)) = Real.exp (-(-m * L)) * Real.exp (-(m * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [this]
      have hx : Real.exp (-(-m * x)) * Real.exp (-(m * x)) = 1 := by rw [← Real.exp_add]; simp
      linear_combination Real.exp (-(m * x)) * b - (s x - m * y x) * hx
    rw [Real.cosh_eq]
    refine mul_left_cancel₀ hm ?_
    linear_combination (a' - b') / 2
  have hb := key 0
  rw [h.base, sub_zero] at hb
  rw [key x, hb, mul_right_comm, mul_div_assoc, div_self (Real.cosh_pos _).ne', mul_one]

/-- **Heat removed** (slope at the base; times conductivity and area). -/
theorem heat (h : IsFin m L Y y s) (hm : m ≠ 0) : -s 0 = m * Y * Real.tanh (m * L) := by
  have hy : y = fun x => Y * Real.cosh (m * (L - x)) / Real.cosh (m * L) := funext (h.eq hm)
  have e := ((((((hasDerivAt_id' (0 : ℝ)).const_sub L).const_mul m).cosh).const_mul Y).div_const
    (Real.cosh (m * L)))
  have hs := h.slope 0
  rw [hy] at hs
  rw [hs.unique e, Real.tanh_eq_sinh_div_cosh]
  simp
  ring

end IsFin

/-- Resistance of insulation from the radius `a` to `r` around a pipe, with the air outside
(conductivity `k`, transfer `t`; per length, times `2π`). -/
noncomputable def insulation (k t a r : ℝ) : ℝ := Real.log (r / a) / k + 1 / (r * t)

/-- **The worst radius is `k / t`**: it lets the most heat through. A pipe thinner than that loses
more heat with a little insulation than without. -/
theorem insulation_le {k t a r : ℝ} (hk : 0 < k) (ht : 0 < t) (ha : 0 < a) (hr : 0 < r) :
    insulation k t a (k / t) ≤ insulation k t a r := by
  have hx : 0 < r / (k / t) := by positivity
  have l := Real.one_sub_inv_le_log_of_pos hx
  rw [Real.log_div hr.ne' (by positivity), inv_div] at l
  unfold insulation
  rw [Real.log_div (by positivity) ha.ne', Real.log_div hr.ne' ha.ne']
  have e1 : 1 / (k / t * t) = 1 / k := by field_simp
  have e2 : 1 / (r * t) = k / t / r / k := by field_simp
  rw [e1, e2, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- Heat radiated between two walls through `n` shields: each gap sees a difference of the fourth
powers of temperatures `d i` and passes the same heat `q = c d i`. -/
structure IsShielded {K : Type} [Field K] (n : ℕ) (c q D : K) (d : Fin (n + 1) → K) : Prop where
  /-- Same heat in each gap. -/
  gap : ∀ i, q = c * d i
  /-- Differences add up. -/
  total : ∑ i, d i = D

/-- **`n` shields divide the heat by `n + 1`.** -/
theorem IsShielded.heat {K : Type} [Field K] {n : ℕ} {c q D : K} {d : Fin (n + 1) → K}
    (h : IsShielded n c q D d) : (n + 1) * q = c * D := by
  rw [← h.total, Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => h.gap i]
  simp

end Conduction

end Englib
