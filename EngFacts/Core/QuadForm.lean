/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Quadratic forms and exact positive-semidefiniteness certificates

Quadratic forms `xᵀ P x` appear throughout engineering: Lyapunov functions
in control, kinetic and strain energy in mechanics. Certificates need to show
that certain matrices are positive semidefinite. Over `ℚ` this is done exactly
with an `LDLᵀ` factorisation with a nonnegative diagonal:
`xᵀ (L D Lᵀ) x = Σᵢ Dᵢ (Lᵀ x)ᵢ² ≥ 0`.

## Main definitions

* `quadForm P x = xᵀ P x`.
* `PSDCert M L D`: `M = L · diag D · Lᵀ` and `D ≥ 0` (decidable).

## Main statements

* `quadForm_mulVec`: `(A x)ᵀ P (A x) = xᵀ (Aᵀ P A) x`.
* `PSDCert.nonneg`: then `xᵀ M x ≥ 0` for every `x`.
* `PSDCert.map_rat`: a certificate over `ℚ` is one over any
  ordered field, e.g. `ℝ`, after casting every entry.
* `quadForm_sub`, `quadForm_smul`, `quadForm_one`,
  `quadForm_ldl`: algebra of quadratic forms.

## Implementation notes

`L` need not be triangular and `M` need not be symmetric: any factorisation
with a nonnegative diagonal is a proof. Used by `EngFacts.Core.Dynamics.Lyapunov`
and `EngFacts.Mechanical.Vibration`.

## Tags

positive semidefinite, LDL factorisation, quadratic form, certificate
-/

open Matrix Finset

namespace EngFacts

section Ring

variable {R : Type} [CommRing R] {σ : Type} [Fintype σ]

/-- Quadratic form `xᵀ P x`. -/
def quadForm (P : Matrix σ σ R) (x : σ → R) : R := x ⬝ᵥ (P *ᵥ x)

/-- `(A x)ᵀ P (A x) = xᵀ (Aᵀ P A) x`. -/
theorem quadForm_mulVec (A P : Matrix σ σ R) (x : σ → R) :
    quadForm P (A *ᵥ x) = quadForm (Aᵀ * P * A) x := by
  simp only [quadForm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end Ring

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
theorem quadForm_sub (M N : Matrix σ σ K) (x : σ → K) :
    quadForm (M - N) x = quadForm M x - quadForm N x := by
  simp only [quadForm, sub_mulVec, dotProduct_sub]

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq σ] in
theorem quadForm_smul (c : K) (M : Matrix σ σ K) (x : σ → K) :
    quadForm (c • M) x = c * quadForm M x := by
  simp only [quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem quadForm_one (x : σ → K) : quadForm (1 : Matrix σ σ K) x = x ⬝ᵥ x := by
  simp [quadForm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `xᵀ (L D Lᵀ) x = Σᵢ Dᵢ (Lᵀ x)ᵢ²`. -/
theorem quadForm_ldl (L : Matrix σ σ K) (D : σ → K) (x : σ → K) :
    quadForm (L * diagonal D * Lᵀ) x = ∑ i, D i * (Lᵀ *ᵥ x) i ^ 2 := by
  unfold quadForm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An `LDLᵀ` certificate that `M` is positive semidefinite. -/
def PSDCert (M L : Matrix σ σ K) (D : σ → K) : Prop :=
  M = L * diagonal D * Lᵀ ∧ ∀ i, 0 ≤ D i

instance (M L : Matrix σ σ K) (D : σ → K) : Decidable (PSDCert M L D) :=
  by unfold PSDCert; infer_instance

theorem PSDCert.nonneg {M L : Matrix σ σ K} {D : σ → K} (h : PSDCert M L D) (x : σ → K) :
    0 ≤ quadForm M x := by
  rw [h.1, quadForm_ldl]
  exact sum_nonneg fun i _ => mul_nonneg (h.2 i) (sq_nonneg _)

/-- Casting a rational certificate entrywise gives a certificate over `K`. -/
theorem PSDCert.map_rat {M L : Matrix σ σ ℚ} {D : σ → ℚ} (h : PSDCert M L D) :
    PSDCert (M.map (Rat.cast : ℚ → K)) (L.map Rat.cast) (fun i => (D i : K)) := by
  refine ⟨?_, fun i => Rat.cast_nonneg.2 (h.2 i)⟩
  have e := congrArg (RingHom.mapMatrix (Rat.castHom K)) h.1
  simpa [RingHom.map_mul, diagonal_map, transpose_map] using e

end EngFacts
