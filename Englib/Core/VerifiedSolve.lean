/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Error bounds for approximate solutions of linear systems

Engineering programs solve `K u = f` (stiffness, conductance, flow networks) in floating point.
Their answer `v` is never exact. This file proves how far `v` can be from the exact solution, from
numbers a checker computes exactly:

* the residual `r = f − K v`;
* a matrix `R` close to the inverse of `K` (any matrix: the solver can send it, or the checker can
  use the inverse of the diagonal);
* a number `q < 1` with every row of `1 − R K` adding up to at most `q` in absolute value.

Then every entry of `u − v` is at most `ρ / (1 − q)`, where `ρ` bounds the entries of `R r`. The
same numbers also prove that `K` is invertible, so the exact solution exists and is unique.

## Main definitions

* `VerifiedSolve.RowSumLe G q`: every row of `G` has `∑ⱼ |Gᵢⱼ| ≤ q` (decidable).

## Main statements

* `VerifiedSolve.error_bound`: **`|uᵢ − vᵢ| ≤ ρ / (1 − q)` for every entry**.
* `VerifiedSolve.isUnit`: `K` is invertible.
* `VerifiedSolve.exists_solution`: an exact solution exists, within the bound of `v`.

## Implementation notes

This is the classical argument of verified numerics (Krawczyk, Rump):
`u − v = R r + (1 − R K)(u − v)`,
and the maximum norm of the second term is at most `q` times that of `u − v`. It needs no
floating-point model: everything is checked in exact arithmetic over any ordered field.

## Tags

linear system, error bound, residual, verified numerics, finite elements
-/

namespace Englib

namespace VerifiedSolve

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Every row of `G` has `∑ⱼ |Gᵢⱼ| ≤ q` (the maximum row sum norm of `G` is at most `q`). -/
def RowSumLe (G : Matrix n n F) (q : F) : Prop := ∀ i, ∑ j, |G i j| ≤ q

instance (G : Matrix n n F) (q : F) : Decidable (RowSumLe G q) := by
  unfold RowSumLe
  infer_instance

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- The error satisfies `u − v = R r + (1 − R K)(u − v)`, with `r = f − K v`. -/
lemma error_eq (K R : Matrix n n F) {u : n → F} (v : n → F) {f : n → F} (hu : K *ᵥ u = f) :
    u - v = R *ᵥ (f - K *ᵥ v) + (1 - R * K) *ᵥ (u - v) := by
  rw [← hu, ← mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
  abel

omit [DecidableEq n] in
/-- If every entry of `e` is at most `M`, every entry of `G e` is at most `q M`. -/
lemma abs_mulVec_le {G : Matrix n n F} {q : F} (hG : RowSumLe G q) {e : n → F} {M : F}
    (hM : ∀ j, |e j| ≤ M) (i : n) : |(G *ᵥ e) i| ≤ q * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i)
  calc |(G *ᵥ e) i| = |∑ j, G i j * e j| := rfl
    _ ≤ ∑ j, |G i j * e j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |G i j| * M := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = (∑ j, |G i j|) * M := (sum_mul _ _ _).symm
    _ ≤ q * M := mul_le_mul_of_nonneg_right (hG i) hM0

/-- **Error bound**: if `1 − R K` has row sums at most `q < 1` and every entry of `R (f − K v)` is
at most `ρ`, then every entry of `u − v` is at most `ρ / (1 − q)`, for the exact solution `u`. -/
theorem error_bound {K R : Matrix n n F} {q ρ : F} (hG : RowSumLe (1 - R * K) q) (hq : q < 1)
    {u v f : n → F} (hu : K *ᵥ u = f) (hρ : ∀ i, |(R *ᵥ (f - K *ᵥ v)) i| ≤ ρ) (i : n) :
    |u i - v i| ≤ ρ / (1 - q) := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => |u j - v j|
  have key := congrFun (error_eq K R v hu) k
  have b := abs_mulVec_le hG (e := u - v) (M := |u k - v k|) (fun j => hk j) k
  have h1 : |u k - v k| ≤ ρ + q * |u k - v k| := by
    have e1 : u k - v k = (R *ᵥ (f - K *ᵥ v)) k + ((1 - R * K) *ᵥ (u - v)) k := key
    calc |u k - v k| = |(R *ᵥ (f - K *ᵥ v)) k + ((1 - R * K) *ᵥ (u - v)) k| := by rw [← e1]
      _ ≤ ρ + q * |u k - v k| := (abs_add_le _ _).trans (add_le_add (hρ k) b)
  have h2 : |u k - v k| ≤ ρ / (1 - q) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hk i).trans h2

/-- **`K` is invertible** when `1 − R K` has row sums below 1. -/
theorem isUnit {K R : Matrix n n F} {q : F} (hG : RowSumLe (1 - R * K) q) (hq : q < 1) :
    IsUnit K := by
  rw [← mulVec_injective_iff_isUnit]
  intro a b hab
  funext i
  have h := error_bound (ρ := 0) hG hq (u := a) (v := b) rfl (fun j => by simp [hab]) i
  rw [zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **An exact solution exists**, and every entry is within `ρ / (1 − q)` of `v`. -/
theorem exists_solution {K R : Matrix n n F} {q ρ : F} (hG : RowSumLe (1 - R * K) q)
    (hq : q < 1) {v f : n → F} (hρ : ∀ i, |(R *ᵥ (f - K *ᵥ v)) i| ≤ ρ) :
    ∃ u, K *ᵥ u = f ∧ ∀ i, |u i - v i| ≤ ρ / (1 - q) := by
  have hK := isUnit hG hq
  have hu : K *ᵥ (K⁻¹ *ᵥ f) = f := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det K).mp hK), one_mulVec]
  exact ⟨K⁻¹ *ᵥ f, hu, error_bound hG hq hu hρ⟩

end VerifiedSolve

end Englib
