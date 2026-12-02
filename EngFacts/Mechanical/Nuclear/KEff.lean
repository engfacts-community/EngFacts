/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Proved bounds of the effective multiplication factor

The discrete criticality problem `F φ = k M φ`: `M` is the loss operator
(leakage, absorption, scattering), `F` the fission production operator, over
any finite set of unknowns (energy groups, cells).

## Main definitions

* `Nuclear.IsMode`: `φ` is a non-negative flux with multiplication factor `k`.
* `Nuclear.ImportanceBound`: an importance vector `w` that brackets `k`.

## Main statements

* `Nuclear.IsMode.mem_Icc`: **every non-negative mode has its `k` in the
  bracket**, whatever program found `w`.
* `Nuclear.IsMode.mem_Icc_real`: the same for real fluxes, from rational data.

## Implementation notes

The vector `w` approximates the adjoint flux; it needs no accuracy to be
valid, only to give a tight bracket. The bracket is about the discrete
problem: discretisation, cross sections and geometry are not covered. That a
non-negative mode exists is not proved here (it is Perron–Frobenius theory).

## Tags

nuclear engineering, k_eff, eigenvalue, adjoint flux, importance
-/

namespace EngFacts

namespace Nuclear

variable {ι K : Type} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `φ` is a non-negative, non-zero flux and `F φ = k M φ`. -/
def IsMode (M F : ι → ι → K) (k : K) (φ : ι → K) : Prop :=
  (∀ j, 0 ≤ φ j) ∧ (∃ j, 0 < φ j) ∧ ∀ i, ∑ j, F i j * φ j = k * ∑ j, M i j * φ j

/-- The importance `w` seen by unknown `j` through the operator `A`: `(wᵀ A)_j`. -/
def weighted (w : ι → K) (A : ι → ι → K) (j : ι) : K := ∑ i, w i * A i j

/-- **Certificate**: `lo wᵀM ≤ wᵀF ≤ hi wᵀM` and `wᵀM > 0`, entry by entry. -/
def ImportanceBound (M F : ι → ι → K) (w : ι → K) (lo hi : K) : Prop :=
  ∀ j, 0 < weighted w M j ∧ lo * weighted w M j ≤ weighted w F j ∧
    weighted w F j ≤ hi * weighted w M j

instance (M F : ι → ι → ℚ) (w : ι → ℚ) (lo hi : ℚ) : Decidable (ImportanceBound M F w lo hi) := by
  unfold ImportanceBound; infer_instance

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Exchange of the two sums. -/
theorem sum_weighted (w : ι → K) (A : ι → ι → K) (φ : ι → K) :
    ∑ j, weighted w A j * φ j = ∑ i, w i * ∑ j, A i j * φ j := by
  simp only [weighted, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- **Every non-negative mode has `k` between `lo` and `hi`.** -/
theorem IsMode.mem_Icc {M F : ι → ι → K} {k lo hi : K} {φ w : ι → K} (h : IsMode M F k φ)
    (hw : ImportanceBound M F w lo hi) : lo ≤ k ∧ k ≤ hi := by
  obtain ⟨h0, ⟨j, hj⟩, he⟩ := h
  have hpos : 0 < ∑ j, weighted w M j * φ j :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).1.le (h0 i))
      ⟨j, Finset.mem_univ j, mul_pos (hw j).1 hj⟩
  have e : ∑ j, weighted w F j * φ j = k * ∑ j, weighted w M j * φ j := by
    rw [sum_weighted, sum_weighted, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]; ring
  constructor
  · refine le_of_mul_le_mul_right ?_ hpos
    rw [← e, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw i).2.1 (h0 i)
  · refine le_of_mul_le_mul_right ?_ hpos
    rw [← e, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hw i).2.2 (h0 i)

/-- The rational certificate bounds the `k` of every **real** mode. -/
theorem IsMode.mem_Icc_real {M F : ι → ι → ℚ} {w : ι → ℚ} {lo hi : ℚ} {k : ℝ} {φ : ι → ℝ}
    (h : IsMode (fun i j => (M i j : ℝ)) (fun i j => (F i j : ℝ)) k φ)
    (hw : ImportanceBound M F w lo hi) : (lo : ℝ) ≤ k ∧ k ≤ hi := by
  refine h.mem_Icc (w := fun i => (w i : ℝ)) fun j => ?_
  have c (A : ι → ι → ℚ) : weighted (fun i => (w i : ℝ)) (fun i j => (A i j : ℝ)) j =
      ((weighted w A j : ℚ) : ℝ) := by
    simp only [weighted]
    push_cast
    rfl
  rw [c, c]
  exact ⟨by exact_mod_cast (hw j).1, by exact_mod_cast (hw j).2.1, by exact_mod_cast (hw j).2.2⟩

end Nuclear

end EngFacts
