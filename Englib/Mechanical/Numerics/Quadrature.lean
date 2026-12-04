/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical integration

Two rules to approximate `∫ f` from `a` to `b`, checked on polynomials whose integral is known
(`cubicIntegral`).

## Main definitions

* `Quadrature.trapezoid`: `(b - a) (f a + f b) / 2`.
* `Quadrature.simpson`: `(b - a) (f a + 4 f m + f b) / 6`.
* `Quadrature.cubicIntegral`: the integral of `c₀ + c₁ x + c₂ x² + c₃ x³`.

## Main statements

* `Quadrature.cubicIntegral_eq`: it is the integral (fundamental theorem of calculus).
* `Quadrature.simpson_exact`: **Simpson's rule is exact for cubics**.
* `Quadrature.trapezoid_error`: the trapezoid rule errs by exactly `c₂ (b - a)³ / 6` on a
  parabola (too much when `c₂ > 0`).

## Tags

numerical integration, Simpson, trapezoid, quadrature
-/

namespace Englib

namespace Quadrature

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Trapezoid rule. -/
def trapezoid (f : K → K) (a b : K) : K := (b - a) * (f a + f b) / 2

/-- Simpson's rule. -/
def simpson (f : K → K) (a b : K) : K := (b - a) * (f a + 4 * f ((a + b) / 2) + f b) / 6

/-- A cubic. -/
def cubic (c₀ c₁ c₂ c₃ x : K) : K := c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3

/-- Integral of the cubic from `a` to `b`. -/
def cubicIntegral (c₀ c₁ c₂ c₃ a b : K) : K :=
  c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 + c₃ * (b ^ 4 - a ^ 4) / 4

/-- It is the integral. -/
theorem cubicIntegral_eq (c₀ c₁ c₂ c₃ a b : ℝ) :
    ∫ x in a..b, cubic c₀ c₁ c₂ c₃ x = cubicIntegral c₀ c₁ c₂ c₃ a b := by
  have h : ∀ x, HasDerivAt (fun x => c₀ * x + c₁ * x ^ 2 / 2 + c₂ * x ^ 3 / 3 + c₃ * x ^ 4 / 4)
      (cubic c₀ c₁ c₂ c₃ x) x := by
    intro x
    have := ((((hasDerivAt_id x).const_mul c₀).add (((hasDerivAt_pow 2 x).const_mul c₁).div_const
      2)).add (((hasDerivAt_pow 3 x).const_mul c₂).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul c₃).div_const 4)
    convert this using 1
    · ext y
      simp
    · simp only [cubic]
      push_cast
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by unfold cubic; fun_prop) a b)]
  unfold cubicIntegral
  ring

/-- **Simpson's rule is exact for cubics.** -/
theorem simpson_exact (c₀ c₁ c₂ c₃ a b : K) :
    simpson (cubic c₀ c₁ c₂ c₃) a b = cubicIntegral c₀ c₁ c₂ c₃ a b := by
  unfold simpson cubic cubicIntegral
  ring

/-- The trapezoid rule errs by `c₂ (b - a)³ / 6` on a parabola. -/
theorem trapezoid_error (c₀ c₁ c₂ a b : K) :
    trapezoid (cubic c₀ c₁ c₂ 0) a b - cubicIntegral c₀ c₁ c₂ 0 a b = c₂ * (b - a) ^ 3 / 6 := by
  unfold trapezoid cubic cubicIntegral
  ring

end Quadrature

end Englib
