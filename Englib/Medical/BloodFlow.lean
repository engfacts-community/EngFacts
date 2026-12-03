/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blood flow

## Main definitions

* `Blood.cost`: cost of a vessel.
* `Blood.IsWindkessel`: pressure between two heart beats.

## Main statements

* `Blood.murray`: **best radius of a vessel** (Murray); `branch`: branching.
* `Blood.IsWindkessel.eq`: the pressure falls exponentially.
* `Blood.narrow`: effect of a narrowing; `fick`: flow from oxygen.

## Implementation notes

Laminar flow in round, rigid vessels. Models only, **not medical advice**.

## Tags

blood flow, Murray, Windkessel, Fick
-/

namespace Englib

namespace Blood

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Cost per length of a vessel of radius `r`: pumping `a / r⁴` (laminar) and blood `b r²`. -/
def cost (a b r : K) : K := a / r ^ 4 + b * r ^ 2

/-- **Best radius** (Murray): the one with `b s⁶ = 2 a`. -/
theorem murray {a b r s : K} (hb : 0 ≤ b) (hr : 0 < r) (hs : s ≠ 0) (he : b * s ^ 6 = 2 * a) :
    cost a b s ≤ cost a b r := by
  have ha : a = b * s ^ 6 / 2 := by linarith
  have e : cost a b r - cost a b s =
      b * ((r ^ 2 - s ^ 2) ^ 2 * (2 * r ^ 2 + s ^ 2)) / (2 * r ^ 4) := by
    rw [cost, cost, ha]
    field_simp
    ring
  have : 0 ≤ b * ((r ^ 2 - s ^ 2) ^ 2 * (2 * r ^ 2 + s ^ 2)) / (2 * r ^ 4) := by positivity
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Branching**: when every vessel has the best radius, flow is `c r³`, so cubes of radii add. -/
theorem branch {c r r₁ r₂ : K} (hc : c ≠ 0) (h : c * r ^ 3 = c * r₁ ^ 3 + c * r₂ ^ 3) :
    r ^ 3 = r₁ ^ 3 + r₂ ^ 3 :=
  mul_left_cancel₀ hc (by rw [h]; ring)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Narrowing**: a radius multiplied by `k` multiplies the resistance `c / r⁴` by `1 / k⁴`. -/
theorem narrow (c r k : K) : c / (k * r) ^ 4 = 1 / k ^ 4 * (c / r ^ 4) := by
  rw [mul_pow, div_mul_div_comm, one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Flow from oxygen** (Fick): oxygen used, over the difference of concentrations. -/
theorem fick {Q use a v : K} (h : Q * a = Q * v + use) (hd : a - v ≠ 0) : Q = use / (a - v) := by
  rw [eq_div_iff hd]
  linear_combination h

/-- Pressure in elastic vessels between two heart beats: compliance `C`, resistance `R`. -/
structure IsWindkessel (C R : ℝ) (p p' : ℝ → ℝ) : Prop where
  /-- Rate of the pressure. -/
  rate : ∀ t, HasDerivAt p (p' t) t
  /-- The blood that leaves comes from the vessels. -/
  balance : ∀ t, C * p' t = -(p t / R)

/-- **The pressure falls exponentially.** -/
theorem IsWindkessel.eq {C R : ℝ} {p p' : ℝ → ℝ} (h : IsWindkessel C R p p') (hC : C ≠ 0)
    (t : ℝ) : p t = p 0 * Real.exp (-(t / (R * C))) := by
  have hd (t : ℝ) : HasDerivAt (fun t => p t * Real.exp (t / (R * C))) 0 t := by
    have e := (h.rate t).fun_mul (((hasDerivAt_id' t).div_const (R * C)).exp)
    convert e using 1
    have hp : p' t = -(p t / (R * C)) := by
      refine mul_left_cancel₀ hC ((h.balance t).trans ?_)
      rw [← div_div]
      field_simp
    rw [hp]
    ring
  have k := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [zero_div, Real.exp_zero, mul_one] at k
  rw [← k, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Blood

end Englib
