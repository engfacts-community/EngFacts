/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temperature of a planet (energy balance)

A planet absorbs `S (1 - a) / 4` per square metre (sunlight `S`, albedo `a`) and radiates
`ε σ T⁴`. In balance the two are equal.

## Main definitions

* `PlanetBalance.Balanced`.

## Main statements

* `PlanetBalance.cooler`: **a higher albedo gives a lower balance temperature**.
* `PlanetBalance.warmer`: a lower emissivity (more greenhouse effect) gives a higher one.

## Implementation notes

One temperature for the whole planet (zero-dimensional model).

## Tags

energy balance, albedo, climate, planetary
-/

namespace Englib

namespace PlanetBalance

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Balance: sunlight `S` (W/m²), albedo `a`, emissivity `ε`, constant `σ`, temperature `T` (K). -/
def Balanced (S a ε σ T : K) : Prop := S * (1 - a) / 4 = ε * σ * T ^ 4

/-- **A higher albedo gives a lower temperature.** -/
theorem cooler {S a a' ε σ T T' : K} (hS : 0 ≤ S) (hεσ : 0 < ε * σ) (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (h : Balanced S a ε σ T) (h' : Balanced S a' ε σ T') (ha : a ≤ a') : T' ≤ T := by
  unfold Balanced at h h'
  have h4 : T' ^ 4 ≤ T ^ 4 := by
    have : ε * σ * T' ^ 4 ≤ ε * σ * T ^ 4 := by
      rw [← h, ← h']
      have : S * (1 - a') ≤ S * (1 - a) := mul_le_mul_of_nonneg_left (by linarith) hS
      linarith
    exact le_of_mul_le_mul_left this hεσ
  exact (pow_le_pow_iff_left₀ hT' hT (by norm_num)).mp h4

/-- A lower emissivity gives a higher temperature. -/
theorem warmer {S a ε ε' σ T T' : K} (hσ : 0 < σ) (hε : 0 < ε') (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (h : Balanced S a ε σ T) (h' : Balanced S a ε' σ T') (he : ε' ≤ ε) : T ≤ T' := by
  unfold Balanced at h h'
  have h4 : T ^ 4 ≤ T' ^ 4 := by
    have e : ε * σ * T ^ 4 = ε' * σ * T' ^ 4 := by rw [← h, ← h']
    have : ε' * σ * T ^ 4 ≤ ε * σ * T ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hσ.le) (by positivity)
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hε hσ)
  exact (pow_le_pow_iff_left₀ hT hT' (by norm_num)).mp h4

end PlanetBalance

end Englib
