/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pharmacokinetics: accumulation under repeated dosing

**Not medical advice.** This module states mathematical properties of a
textbook model; it must not be used to choose doses for patients.

In the one-compartment model with first-order elimination (rate constant
`k`), a drug given as an intravenous bolus every `τ` hours keeps the fraction
`r = e^{−kτ}` of the amount present at each new dose. If one dose raises the
concentration by `d = Dose / V`, the peak just after dose `n + 1` is

`Cₙ = d (1 + r + ⋯ + rⁿ)`,

which increases with `n` and stays below the steady-state peak `d / (1 − r)`
(the accumulation factor is `1 / (1 − r)`). The trough just before the next
dose is `r Cₙ`.

## Main definitions

* `Dosing.peak d r n`: peak concentration after dose `n + 1`.

## Main statements

* `Dosing.peak_succ`: `C_{n+1} = r Cₙ + d`.
* `Dosing.peak_mono`: peaks increase.
* `Dosing.peak_le`: every peak is below `d / (1 − r)`, so a steady-state peak
  below a toxic threshold keeps every peak below it.
* `Dosing.retained_lt_one`: `e^{−kτ} < 1` for `k, τ > 0`.

## Implementation notes

Linear kinetics, instantaneous distribution, identical doses at equal
intervals. Absorption phases, nonlinear elimination, multiple compartments
and variability between patients are not covered.

## References

* [M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*][rowland2011]

## Tags

pharmacokinetics, repeated dosing, accumulation, steady state
-/

open Finset

namespace EngFacts

namespace Dosing

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Peak concentration just after dose `n + 1`: `d (1 + r + ⋯ + rⁿ)`. -/
def peak (d r : F) (n : ℕ) : F := d * ∑ i ∈ range (n + 1), r ^ i

variable {d r : F}

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Each dose adds `d` to what is left of the previous peak. -/
theorem peak_succ (n : ℕ) : peak d r (n + 1) = r * peak d r n + d := by
  simp only [peak]
  rw [sum_range_succ', mul_add, pow_zero, mul_one, mul_sum, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- Peaks increase from dose to dose. -/
theorem peak_mono (hd : 0 ≤ d) (hr : 0 ≤ r) (n : ℕ) : peak d r n ≤ peak d r (n + 1) := by
  simp only [peak]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [sum_range_succ _ (n + 1)]
  exact le_add_of_nonneg_right (pow_nonneg hr _)

/-- **Accumulation bound**: every peak is below the steady-state peak
`d / (1 − r)`. -/
theorem peak_le (hd : 0 ≤ d) (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) : peak d r n ≤ d / (1 - r) := by
  have h1 : 0 < 1 - r := by linarith
  have hg := geom_sum_mul r (n + 1)
  have hs : (∑ i ∈ range (n + 1), r ^ i) * (1 - r) = 1 - r ^ (n + 1) := by linear_combination -hg
  have hp : 0 ≤ r ^ (n + 1) := pow_nonneg hr _
  unfold peak
  rw [le_div_iff₀ h1, mul_assoc, hs]
  nlinarith

/-- With elimination (`k > 0`) and a dosing interval `τ > 0`, the retained
fraction `e^{−kτ}` is below 1. -/
theorem retained_lt_one {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) : Real.exp (-(k * τ)) < 1 :=
  Real.exp_lt_one_iff.2 (by nlinarith)

end Dosing

end EngFacts
