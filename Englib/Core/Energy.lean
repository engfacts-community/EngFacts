/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Energy theorems of linear structures

A linear elastic structure (a truss, a frame, a finite element model) with stiffness matrix `K`
moves by `u` under the loads `f` when `K u = f`. Three classical theorems follow from `K` being
symmetric:

* Maxwell–Betti: the work of loads `f₁` on the displacements of `f₂` equals the work of `f₂` on
  the displacements of `f₁`.
* Minimum potential energy: among all displacements `w`, the equilibrium one makes
  `Π(w) = ½ wᵀ K w − fᵀ w` smallest (when `K` is positive semidefinite, as a stable structure's is).
* Clapeyron: at equilibrium the energy is `−½ fᵀ u`.

## Main definitions

* `Energy.potential K f w`: `½ wᵀ K w − fᵀ w`.

## Main statements

* `Energy.betti`: **`(K u₁) ⬝ u₂ = u₁ ⬝ (K u₂)`**.
* `Energy.potential_sub`: `Π(w) − Π(u) = ½ (w − u)ᵀ K (w − u)` at equilibrium.
* `Energy.potential_min`: **the equilibrium has the least potential energy**.
* `Energy.eq_of_potential_le`: with `K` positive definite, it is the only one.
* `Energy.potential_eq`: Clapeyron, `Π(u) = −½ fᵀ u`.

## Implementation notes

Any ordered field, any finite index type. The results are the basis of the finite element method
(Rayleigh–Ritz) and of energy checks of computed displacements.

## Tags

potential energy, Maxwell–Betti, reciprocity, Clapeyron, stiffness matrix, finite elements
-/

namespace Englib

namespace Energy

open Matrix

variable {n : Type*} [Fintype n]
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Potential energy `½ wᵀ K w − fᵀ w` of the displacement `w` under the loads `f`. -/
def potential (K : Matrix n n F) (f w : n → F) : F := w ⬝ᵥ (K *ᵥ w) / 2 - f ⬝ᵥ w

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **Maxwell–Betti reciprocity**: for a symmetric `K`, `(K u₁) ⬝ u₂ = u₁ ⬝ (K u₂)`. -/
theorem betti {K : Matrix n n F} (hK : Kᵀ = K) (u₁ u₂ : n → F) :
    (K *ᵥ u₁) ⬝ᵥ u₂ = u₁ ⬝ᵥ (K *ᵥ u₂) := by
  conv_rhs => rw [dotProduct_mulVec, ← hK, vecMul_transpose]

/-- At equilibrium, `Π(w) − Π(u) = ½ (w − u)ᵀ K (w − u)`. -/
theorem potential_sub {K : Matrix n n F} (hK : Kᵀ = K) {u f : n → F} (hu : K *ᵥ u = f)
    (w : n → F) : potential K f w - potential K f u = (w - u) ⬝ᵥ (K *ᵥ (w - u)) / 2 := by
  have s : u ⬝ᵥ (K *ᵥ w) = w ⬝ᵥ (K *ᵥ u) := by rw [← betti hK, dotProduct_comm]
  have eE : (K *ᵥ u) ⬝ᵥ w = w ⬝ᵥ (K *ᵥ u) := dotProduct_comm _ _
  have eG : (K *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (K *ᵥ u) := dotProduct_comm _ _
  unfold potential
  rw [← hu]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  linear_combination (-1 : F) * eE + eG + (1 / 2 : F) * s

/-- **Minimum potential energy**: for a symmetric, positive semidefinite `K`, the equilibrium `u`
has the least potential energy. -/
theorem potential_min {K : Matrix n n F} (hK : Kᵀ = K) (hpsd : ∀ d, 0 ≤ d ⬝ᵥ (K *ᵥ d))
    {u f : n → F} (hu : K *ᵥ u = f) (w : n → F) : potential K f u ≤ potential K f w := by
  have h1 := potential_sub hK hu w
  have h2 := hpsd (w - u)
  linarith

/-- With `K` positive definite, the equilibrium is the only displacement of least energy. -/
theorem eq_of_potential_le {K : Matrix n n F} (hK : Kᵀ = K)
    (hpd : ∀ d, d ≠ 0 → 0 < d ⬝ᵥ (K *ᵥ d)) {u f : n → F} (hu : K *ᵥ u = f) {w : n → F}
    (h : potential K f w ≤ potential K f u) : w = u := by
  by_contra hne
  have h1 := hpd (w - u) (sub_ne_zero.mpr hne)
  have h2 := potential_sub hK hu w
  linarith

/-- **Clapeyron**: at equilibrium the potential energy is `−½ fᵀ u`. -/
theorem potential_eq {K : Matrix n n F} {u f : n → F} (hu : K *ᵥ u = f) :
    potential K f u = -(f ⬝ᵥ u) / 2 := by
  unfold potential
  rw [hu, dotProduct_comm u f]
  ring

end Energy

end Englib
