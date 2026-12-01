/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import EngFacts.Core.QuadForm

/-!
# Derivatives of quadratic forms along trajectories

For a differentiable trajectory `x : ℝ → σ → ℝ`, the quadratic form
`t ↦ x(t)ᵀ P x(t)` has derivative `ẋᵀ P x + xᵀ P ẋ`, which equals
`2 ẋᵀ P x` when `P` is symmetric. These are the computations behind Lyapunov
functions in continuous time and the energy balance of mechanical systems.

## Main statements

* `hasDerivAt_quadForm`: the derivative of `t ↦ quadForm P (x t)`.
* `quadForm_deriv_symm`: `ẋᵀ P x + xᵀ P ẋ = 2 ẋᵀ P x` for symmetric `P`.

## Tags

quadratic form, derivative, energy
-/

open Matrix

namespace EngFacts

variable {σ : Type} [Fintype σ]

/-- Derivative of `t ↦ x(t)ᵀ P x(t)` along a differentiable `x`. -/
theorem hasDerivAt_quadForm (P : Matrix σ σ ℝ) {x : ℝ → σ → ℝ} {x' : σ → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => quadForm P (x s)) (x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x')) t := by
  have hi : ∀ i, HasDerivAt (fun s => x s i) (x' i) t := fun i => hasDerivAt_pi.1 hx i
  have hP : ∀ i, HasDerivAt (fun s => ∑ j, P i j * x s j) (∑ j, P i j * x' j) t :=
    fun i => HasDerivAt.fun_sum fun j _ => (hi j).const_mul (P i j)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hi i).mul (hP i)
  simp only [quadForm, dotProduct, mulVec]
  convert hs using 1
  rw [← Finset.sum_add_distrib]

/-- For symmetric `P`: `yᵀ P x + xᵀ P y = 2 yᵀ P x`. -/
theorem quadForm_deriv_symm {R : Type} [CommRing R] {P : Matrix σ σ R} (hP : Pᵀ = P)
    (x y : σ → R) : y ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ y) = 2 * (y ⬝ᵥ (P *ᵥ x)) := by
  have : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
  rw [this]; ring

end EngFacts
