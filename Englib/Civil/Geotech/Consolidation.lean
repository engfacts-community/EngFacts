/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clay that sinks slowly

## Main definitions

* `Consolidation.mode`: one wave of water pressure in clay.
* `Consolidation.IsScheme`: step-by-step computation of the pressure.

## Main statements

* `Consolidation.mode_time`, `mode_depth`: **a wave obeys the law** `∂u/∂t = c ∂²u/∂z²`.
* `Consolidation.abs_sum_le`: **all waves die out at least as fast as the slowest**.
* `Consolidation.time_scale`: twice the thickness, four times the time.
* `Consolidation.IsScheme.mem`: **a computation with small steps never overshoots**.

## Implementation notes

One dimension, constant properties, small strains (Terzaghi). Creep after the water has left is not
modelled.

## Tags

consolidation, Terzaghi, settlement, diffusion
-/

open Finset

namespace Englib

namespace Consolidation

/-- One wave of pressure at the depth `z` and time `t`: wave number `k`, coefficient `c`. -/
noncomputable def mode (c k t z : ℝ) : ℝ := Real.exp (-(c * k ^ 2 * t)) * Real.sin (k * z)

/-- Rate in time. -/
theorem mode_time (c k t z : ℝ) :
    HasDerivAt (fun t => mode c k t z) (-(c * k ^ 2) * mode c k t z) t := by
  have e := (((hasDerivAt_id' t).const_mul (c * k ^ 2)).fun_neg.exp).mul_const (Real.sin (k * z))
  unfold mode
  convert e using 1
  ring

/-- Slope and curvature in depth: together with `mode_time`, **the wave obeys the law**. -/
theorem mode_depth (c k t z : ℝ) :
    HasDerivAt (fun z => mode c k t z) (Real.exp (-(c * k ^ 2 * t)) * (k * Real.cos (k * z))) z ∧
      HasDerivAt (fun z => Real.exp (-(c * k ^ 2 * t)) * (k * Real.cos (k * z)))
        (-k ^ 2 * mode c k t z) z := by
  have hk := (hasDerivAt_id' z).const_mul k
  constructor
  · unfold mode
    convert hk.sin.const_mul (Real.exp (-(c * k ^ 2 * t))) using 1
    ring
  · unfold mode
    convert (hk.cos.const_mul k).const_mul (Real.exp (-(c * k ^ 2 * t))) using 1
    ring

/-- **All waves die out at least as fast as the slowest one** (wave number `κ`). -/
theorem abs_sum_le {ι : Type} [Fintype ι] {c κ t z : ℝ} (a k : ι → ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hκ : 0 ≤ κ) (hk : ∀ i, κ ≤ k i) :
    |∑ i, a i * mode c (k i) t z| ≤ Real.exp (-(c * κ ^ 2 * t)) * ∑ i, |a i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mode, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans ?_
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have := pow_le_pow_left₀ hκ (hk i) 2
  gcongr

/-- **Twice the thickness, four times the time**: wave number `m / H`. -/
theorem time_scale {c m H t : ℝ} (hH : H ≠ 0) :
    c * (m / (2 * H)) ^ 2 * (4 * t) = c * (m / H) ^ 2 * t := by
  field_simp
  ring

/-- Step-by-step computation: pressure `u k i` at the step `k` and depth `i`; `r` is
`c Δt / Δz²`. -/
def IsScheme {K : Type} [Field K] (r : K) (u : ℕ → ℤ → K) : Prop :=
  ∀ k i, u (k + 1) i = u k i + r * (u k (i - 1) - 2 * u k i + u k (i + 1))

/-- **With small steps, `r ≤ 1/2`, the computation never overshoots.** -/
theorem IsScheme.mem {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r lo hi : K}
    {u : ℕ → ℤ → K} (h : IsScheme r u) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2)
    (hu : ∀ i, lo ≤ u 0 i ∧ u 0 i ≤ hi) (k : ℕ) (i : ℤ) : lo ≤ u k i ∧ u k i ≤ hi := by
  induction k generalizing i with
  | zero => exact hu i
  | succ k ih =>
    have e : u (k + 1) i = (1 - 2 * r) * u k i + r * u k (i - 1) + r * u k (i + 1) := by
      rw [h k i]
      ring
    have s : 0 ≤ 1 - 2 * r := by linarith
    rw [e]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (ih i).1 s, mul_le_mul_of_nonneg_left (ih (i - 1)).1 h0,
        mul_le_mul_of_nonneg_left (ih (i + 1)).1 h0]
    · linarith [mul_le_mul_of_nonneg_left (ih i).2 s, mul_le_mul_of_nonneg_left (ih (i - 1)).2 h0,
        mul_le_mul_of_nonneg_left (ih (i + 1)).2 h0]

end Consolidation

end Englib
