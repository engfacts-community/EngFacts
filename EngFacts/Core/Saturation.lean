/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturation (hyperbolic) kinetics

The function `s ↦ a s / (K + s)` describes rates that grow linearly at low
concentration and level off at a maximum `a`: enzyme kinetics
(Michaelis–Menten), microbial growth (Monod), adsorption (Langmuir), and
many other saturating processes. `K` is the half-saturation constant: the
rate is `a / 2` at `s = K`.

## Main definitions

* `saturation a K s`: the value `a s / (K + s)`.

## Main statements

* `saturation_nonneg`, `saturation_lt`: `0 ≤ f s < a`.
* `saturation_half`: `f K = a / 2`.
* `saturation_le_saturation`, `saturation_lt_saturation_iff`: `f` is
  increasing in `s`, strictly when `a > 0`.
* `saturation_anti_K`: a larger half-saturation constant gives a smaller rate.
* `saturation_inverse`: the concentration at which the rate is `y < a` is
  `K y / (a − y)`.
* `inv_saturation`: the double-reciprocal (Lineweaver–Burk) form
  `1 / f s = (K / a) (1 / s) + 1 / a`.

## Implementation notes

The statements hold over any ordered field, so they can be checked exactly
over `ℚ` and used over `ℝ`. Shared by `EngFacts.IndustrialBiotech` (enzymes)
and `EngFacts.EnvironmentalBiotech` (microbial growth).

## References

* [L. Michaelis and M. L. Menten, *Die Kinetik der Invertinwirkung*][michaelis1913]
* [J. Monod, *The growth of bacterial cultures*][monod1949]

## Tags

Michaelis–Menten, Monod, saturation kinetics, half-saturation constant
-/

namespace EngFacts

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Saturating rate `a s / (K + s)`, with maximum `a` and half-saturation
constant `K`. -/
def saturation (a K s : F) : F := a * s / (K + s)

variable {a K s t : F}

/-- The rate is nonnegative. -/
theorem saturation_nonneg (ha : 0 ≤ a) (hK : 0 < K) (hs : 0 ≤ s) : 0 ≤ saturation a K s := by
  unfold saturation; positivity

/-- The rate stays below its maximum `a`. -/
theorem saturation_lt (ha : 0 < a) (hK : 0 < K) (hs : 0 ≤ s) : saturation a K s < a := by
  unfold saturation
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- At the half-saturation constant the rate is half the maximum. -/
theorem saturation_half (hK : 0 < K) : saturation a K K = a / 2 := by
  unfold saturation
  field_simp
  ring

/-- The rate increases with the concentration. -/
theorem saturation_le_saturation (ha : 0 ≤ a) (hK : 0 < K) (hs : 0 ≤ s) (hst : s ≤ t) :
    saturation a K s ≤ saturation a K t := by
  unfold saturation
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg ha hK.le]

/-- With `a > 0` the rate is strictly increasing: rates compare as the
concentrations do. -/
theorem saturation_lt_saturation_iff (ha : 0 < a) (hK : 0 < K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    saturation a K s < saturation a K t ↔ s < t := by
  unfold saturation
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor
  · intro h; nlinarith [mul_pos ha hK]
  · intro h; nlinarith [mul_pos ha hK]

/-- A larger half-saturation constant gives a smaller rate. -/
theorem saturation_anti_K {K' : F} (ha : 0 ≤ a) (hK : 0 < K) (hKK' : K ≤ K') (hs : 0 ≤ s) :
    saturation a K' s ≤ saturation a K s := by
  unfold saturation
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg ha hs]

/-- **Inverse**: the rate `y`, with `0 ≤ y < a`, is reached at the
concentration `K y / (a − y)`. -/
theorem saturation_inverse {y : F} (hK : 0 < K) (hy : 0 ≤ y) (hya : y < a) :
    saturation a K (K * y / (a - y)) = y := by
  unfold saturation
  have h1 : a - y ≠ 0 := by linarith
  have h2 : K + K * y / (a - y) = K * a / (a - y) := by field_simp; ring
  rw [h2]
  have h3 : K * a ≠ 0 := mul_ne_zero hK.ne' (by linarith)
  field_simp
  exact mul_div_cancel_left₀ y (by linarith : a ≠ 0)

/-- **Double-reciprocal (Lineweaver–Burk) form**: `1 / f s` is affine in
`1 / s`, with slope `K / a` and intercept `1 / a`. -/
theorem inv_saturation (ha : 0 < a) (hK : 0 < K) (hs : 0 < s) :
    1 / saturation a K s = K / a * (1 / s) + 1 / a := by
  unfold saturation
  field_simp

end EngFacts
