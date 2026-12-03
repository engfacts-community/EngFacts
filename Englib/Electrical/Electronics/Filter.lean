/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filters

## Main definitions

* `Filter.butterworth`, `Filter.resonant`: share of power passed, as a function of the frequency.

## Main statements

* `Filter.rc`: power passed by a resistor and a capacitor.
* `Filter.butterworth_anti`, `butterworth_one`: passes less at higher frequency; half at the cutoff.
* `Filter.butterworth_order`: **a higher order cuts more sharply**.
* `Filter.resonant_le`: **peak of a resonance**; `resonant_le_one`: no peak with enough damping.

## Implementation notes

Steady sine waves; frequencies relative to the cutoff or to the resonance.

## Tags

filter, Butterworth, resonance
-/

namespace Englib

namespace Filter

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Butterworth filter of order `n` at the relative frequency `x`. -/
def butterworth (n : ℕ) (x : K) : K := 1 / (1 + (x ^ 2) ^ n)

/-- **Resistor and capacitor**: input `a`, output with parts `p`, `q` in and out of phase. The
squared output is the one of order 1 at `x = ω R C`. -/
theorem rc {a p q x : K} (h1 : p - x * q = a) (h2 : q + x * p = 0) :
    p ^ 2 + q ^ 2 = butterworth 1 x * a ^ 2 := by
  have : 1 + (x ^ 2) ^ 1 ≠ 0 := by positivity
  rw [butterworth, one_div, inv_mul_eq_div, eq_div_iff this, ← h1]
  linear_combination (q + x * p) * h2

/-- At the cutoff half the power passes, for every order. -/
theorem butterworth_one (n : ℕ) : butterworth n (1 : K) = 1 / 2 := by
  norm_num [butterworth]

/-- **Less passes at a higher frequency.** -/
theorem butterworth_anti (n : ℕ) {x y : K} (h0 : 0 ≤ x) (h : x ≤ y) :
    butterworth n y ≤ butterworth n x := by
  unfold butterworth
  have := pow_le_pow_left₀ (sq_nonneg x) (pow_le_pow_left₀ h0 h 2) n
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **A higher order cuts more sharply** above the cutoff. -/
theorem butterworth_order {m n : ℕ} (hmn : m ≤ n) {x : K} (hx : 1 ≤ x) :
    butterworth n x ≤ butterworth m x := by
  unfold butterworth
  have := pow_le_pow_right₀ (one_le_pow₀ hx (n := 2)) hmn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Resonance with damping `z` at the relative frequency `x`. -/
def resonant (z x : K) : K := 1 / ((1 - x ^ 2) ^ 2 + (2 * z * x) ^ 2)

/-- **Peak of a resonance.** -/
theorem resonant_le {z : K} (hz : 0 < z) (hz1 : z < 1) (x : K) :
    resonant z x ≤ 1 / (4 * z ^ 2 * (1 - z ^ 2)) := by
  have : 0 < 1 - z ^ 2 := by nlinarith
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [sq_nonneg (x ^ 2 - (1 - 2 * z ^ 2))]

/-- **No peak with enough damping.** -/
theorem resonant_le_one {z : K} (hz : 1 / 2 ≤ z ^ 2) (x : K) : resonant z x ≤ 1 := by
  unfold resonant
  have : 1 ≤ (1 - x ^ 2) ^ 2 + (2 * z * x) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg x) (show 0 ≤ 4 * z ^ 2 - 2 by linarith)]
  exact div_le_one_of_le₀ this (by linarith)

end Filter

end Englib
