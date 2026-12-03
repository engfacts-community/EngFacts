/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How far a controlled machine can drift

The state `x` is the distance from the target. At each step `x[k+1] = A[k] x[k] + w[k]`, with an
unknown, bounded disturbance `w` and a matrix `A[k]` known up to a tolerance.

## Main definitions

* `Drift.Steps`: the machine.
* `Drift.Loop`, `Drift.Loop.Check`: exact check of a box that the state never leaves.

## Main statements

* `Drift.Steps.abs_le`: **a state that starts in the box stays in it forever**.
* `Drift.Steps.abs_le_of_start`: from outside, it comes back at a known rate.
* `Drift.Loop.abs_le`: what the check proves, for real numbers.
* `Drift.integral_no_error`: with integral action, **a machine at rest is on target**.

## Implementation notes

The matrix and the disturbance may change at every step, within their bounds. A stable machine may
have no such box: a refusal does not prove that it drifts. Between two steps nothing is claimed.

## Tags

control, robustness, invariant box, bounded disturbance, integral action
-/

open Finset Matrix

namespace Englib

namespace Drift

variable {n : ℕ}

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A machine whose matrix entries are at most `N` in size, with disturbances at most `δ`. -/
structure Steps (N : Matrix (Fin n) (Fin n) K) (δ : Fin n → K) (x : ℕ → Fin n → K) : Prop where
  /-- Each step uses a matrix and a disturbance within the bounds. -/
  step : ∀ k, ∃ (A : Matrix (Fin n) (Fin n) K) (w : Fin n → K), (∀ i j, |A i j| ≤ N i j) ∧
    (∀ i, |w i| ≤ δ i) ∧ ∀ i, x (k + 1) i = ∑ j, A i j * x k j + w i

namespace Steps

variable {N : Matrix (Fin n) (Fin n) K} {δ s : Fin n → K} {x : ℕ → Fin n → K}

/-- One step from a box. -/
theorem abs_succ_le (h : Steps N δ x) {k : ℕ} {b : Fin n → K} (hb : ∀ i, |x k i| ≤ b i)
    (i : Fin n) : |x (k + 1) i| ≤ ∑ j, N i j * b j + δ i := by
  obtain ⟨A, w, hA, hw, e⟩ := h.step k
  rw [e i]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_) (hw i))
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hA i j) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))

/-- **A state that starts in the box stays in it forever.** -/
theorem abs_le (h : Steps N δ x) (hs : ∀ i, ∑ j, N i j * s j + δ i ≤ s i)
    (h0 : ∀ i, |x 0 i| ≤ s i) (k : ℕ) (i : Fin n) : |x k i| ≤ s i := by
  induction k generalizing i with
  | zero => exact h0 i
  | succ k ih => exact (h.abs_succ_le ih i).trans (hs i)

/-- **From outside the box, the state comes back** at the rate `ρ` per step: the start is at most
`c` times the box. -/
theorem abs_le_of_start (h : Steps N δ x) {ρ c : K} (hN : ∀ i, ∑ j, N i j * s j ≤ ρ * s i)
    (hs : ∀ i, ρ * s i + δ i ≤ s i) (hρ : 0 ≤ ρ) (hc : 1 ≤ c) (h0 : ∀ i, |x 0 i| ≤ c * s i)
    (k : ℕ) (i : Fin n) : |x k i| ≤ (1 + ρ ^ k * (c - 1)) * s i := by
  induction k generalizing i with
  | zero => simpa using h0 i
  | succ k ih =>
    refine (h.abs_succ_le ih i).trans ?_
    have e : ∑ j, N i j * ((1 + ρ ^ k * (c - 1)) * s j) =
        (1 + ρ ^ k * (c - 1)) * ∑ j, N i j * s j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hp : 0 ≤ 1 + ρ ^ k * (c - 1) :=
      add_nonneg zero_le_one (mul_nonneg (pow_nonneg hρ k) (sub_nonneg.mpr hc))
    have h1 := mul_le_mul_of_nonneg_left (hN i) hp
    have h2 := hs i
    rw [e, pow_succ]
    linarith

end Steps

/-- **Integral action**: the controller adds up the errors `target - y`. If its sum is at rest,
the machine is exactly on target. -/
theorem integral_no_error {z y : ℕ → K} {target g : K} (hg : g ≠ 0)
    (h : ∀ k, z (k + 1) = z k + g * (target - y k)) {k : ℕ} (hz : z (k + 1) = z k) :
    y k = target := by
  have e : g * (target - y k) = 0 := by linarith [h k]
  linarith [(mul_eq_zero.mp e).resolve_left hg]

end Field

/-- A control loop with exact data. -/
structure Loop (n : ℕ) where
  /-- Nominal matrix. -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- Tolerance of each entry of the matrix. -/
  spread : Matrix (Fin n) (Fin n) ℚ
  /-- Largest disturbance at each step. -/
  disturbance : Fin n → ℚ
  /-- Largest start. -/
  start : Fin n → ℚ
  /-- The claimed box. -/
  box : Fin n → ℚ
  /-- Largest allowed distance from the target. -/
  limit : Fin n → ℚ

namespace Loop

variable (c : Loop n)

/-- Meaningful data. -/
def Sound : Prop :=
  (∀ i, 0 ≤ c.start i) ∧ (∀ i, 0 ≤ c.disturbance i) ∧ ∀ p : Fin n × Fin n, 0 ≤ c.spread p.1 p.2

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- One step from the box stays in the box. -/
def Stays : Prop :=
  ∀ i, c.start i ≤ c.box i ∧ c.box i ≤ c.limit i ∧
    ∑ j, (|c.A i j| + c.spread i j) * c.box j + c.disturbance i ≤ c.box i

instance decidableStays : Decidable c.Stays := by unfold Stays; infer_instance

/-- **Exact check** of the box. -/
def Check : Prop := c.Sound ∧ c.Stays

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

/-- A real machine described by the data. -/
structure Follows (x : ℕ → Fin n → ℝ) : Prop where
  /-- The start. -/
  start : ∀ i, |x 0 i| ≤ c.start i
  /-- Each step. -/
  step : ∀ k, ∃ (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ),
    (∀ i j, |A i j - c.A i j| ≤ c.spread i j) ∧ (∀ i, |w i| ≤ c.disturbance i) ∧
      ∀ i, x (k + 1) i = ∑ j, A i j * x k j + w i

variable {c}

/-- **The machine never goes beyond the limit.** -/
theorem abs_le (h : c.Check) {x : ℕ → Fin n → ℝ} (hx : c.Follows x) (k : ℕ) (i : Fin n) :
    |x k i| ≤ c.limit i := by
  have hs : Steps (Matrix.of fun i j => ((|c.A i j| + c.spread i j : ℚ) : ℝ))
      (fun i => (c.disturbance i : ℝ)) x := ⟨fun k => by
    obtain ⟨A, w, hA, hw, e⟩ := hx.step k
    refine ⟨A, w, fun i j => ?_, hw, e⟩
    have h1 := abs_sub_abs_le_abs_sub (A i j) (c.A i j)
    have h2 := hA i j
    simp only [Matrix.of_apply]
    push_cast
    linarith⟩
  refine (hs.abs_le (s := fun i => (c.box i : ℝ)) (fun i => ?_) (fun i => ?_) k i).trans ?_
  · simp only [Matrix.of_apply]
    exact_mod_cast (h.2 i).2.2
  · exact (hx.start i).trans (by exact_mod_cast (h.2 i).1)
  · exact_mod_cast (h.2 i).2.1

end Loop

end Drift

end Englib
