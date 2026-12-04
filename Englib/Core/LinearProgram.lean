/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Linear programs: certificates of optimality

Many engineering problems are linear programs: the cheapest mix of materials, the dispatch of
power plants, the plastic collapse load of a frame. A solver gives a plan `x`. To check that `x`
is (nearly) the best, the solver also gives prices `y` for the constraints (the dual solution).
Any plan that meets the constraints costs at least `b ⬝ y`. So if `x` costs at most `b ⬝ y + ε`,
no plan is cheaper than `x` by more than `ε`.

The problem: minimise `c ⬝ x` with `A x ≥ b` and `x ≥ 0`.
The prices: `y ≥ 0` with `yᵀ A ≤ c`.

## Main definitions

* `LinearProgram.Feasible A b x`: `x` meets the constraints (decidable).
* `LinearProgram.DualFeasible A c y`: `y` are valid prices (decidable).

## Main statements

* `LinearProgram.weak_duality`: **every plan costs at least `b ⬝ y`**.
* `LinearProgram.near_optimal`: **if `c ⬝ x − b ⬝ y ≤ ε`, no plan is cheaper than `x` by more
  than `ε`**.
* `LinearProgram.optimal`: with no gap, `x` is the cheapest.

## Implementation notes

Only weak duality is proved, and only it is needed: the checker never trusts the solver, it checks
`x`, `y` and the gap with exact arithmetic. Strong duality (the gap can always be closed) is a
property of the solver, not of the certificate.

## Tags

linear programming, duality, optimality certificate, optimisation
-/

namespace Englib

namespace LinearProgram

open Matrix Finset

variable {m n : Type*} [Fintype m] [Fintype n]
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The plan `x` meets the constraints: `A x ≥ b` and `x ≥ 0`. -/
def Feasible (A : Matrix m n F) (b : m → F) (x : n → F) : Prop :=
  (∀ i, b i ≤ (A *ᵥ x) i) ∧ ∀ j, 0 ≤ x j

/-- The prices `y` are valid: `y ≥ 0` and `yᵀ A ≤ c`. -/
def DualFeasible (A : Matrix m n F) (c : n → F) (y : m → F) : Prop :=
  (∀ j, (y ᵥ* A) j ≤ c j) ∧ ∀ i, 0 ≤ y i

instance (A : Matrix m n F) (b : m → F) (x : n → F) : Decidable (Feasible A b x) := by
  unfold Feasible
  infer_instance

instance (A : Matrix m n F) (c : n → F) (y : m → F) : Decidable (DualFeasible A c y) := by
  unfold DualFeasible
  infer_instance

/-- **Weak duality**: every plan that meets the constraints costs at least `b ⬝ y`. -/
theorem weak_duality {A : Matrix m n F} {b : m → F} {c : n → F} {x : n → F} {y : m → F}
    (hx : Feasible A b x) (hy : DualFeasible A c y) : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  calc b ⬝ᵥ y = ∑ i, b i * y i := rfl
    _ ≤ ∑ i, (A *ᵥ x) i * y i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx.1 i) (hy.2 i)
    _ = (A *ᵥ x) ⬝ᵥ y := rfl
    _ = y ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _
    _ = (y ᵥ* A) ⬝ᵥ x := dotProduct_mulVec _ _ _
    _ = ∑ j, (y ᵥ* A) j * x j := rfl
    _ ≤ ∑ j, c j * x j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.1 j) (hx.2 j)
    _ = c ⬝ᵥ x := rfl

/-- **Nearly optimal**: if `c ⬝ x − b ⬝ y ≤ ε`, no plan is cheaper than `x` by more than `ε`. -/
theorem near_optimal {A : Matrix m n F} {b : m → F} {c : n → F} {x : n → F} {y : m → F} {ε : F}
    (hy : DualFeasible A c y) (gap : c ⬝ᵥ x - b ⬝ᵥ y ≤ ε) {x' : n → F} (hx' : Feasible A b x') :
    c ⬝ᵥ x ≤ c ⬝ᵥ x' + ε := by
  have := weak_duality hx' hy
  linarith

/-- **Optimal**: if `x` costs exactly `b ⬝ y`, no plan is cheaper. -/
theorem optimal {A : Matrix m n F} {b : m → F} {c : n → F} {x : n → F} {y : m → F}
    (hy : DualFeasible A c y) (eq : c ⬝ᵥ x = b ⬝ᵥ y) {x' : n → F} (hx' : Feasible A b x') :
    c ⬝ᵥ x ≤ c ⬝ᵥ x' := by
  have := weak_duality hx' hy
  linarith

end LinearProgram

end Englib
