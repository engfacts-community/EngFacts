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
# Heat lost by radiation

A small grey body (emissivity `ε`, area `A`, temperature `T₁`) in large surroundings at `T₂`:
`q = ε σ A (T₁⁴ - T₂⁴)`.

## Main definitions

* `Radiation.net`: the net exchange (W).
* `Radiation.stefanBoltzmann`: `σ ≈ 5.670374419 × 10⁻⁸` W/(m² K⁴) (CODATA 2018, rounded: σ is
  derived from exact constants but is not itself a rational number).

## Main statements

* `Radiation.net_nonneg_iff`: **heat flows from hot to cold**.
* `Radiation.net_factor`: `q = ε σ A (T₁² + T₂²)(T₁ + T₂)(T₁ - T₂)`, the radiation coefficient.

## Implementation notes

Absolute temperatures (K). Grey, diffuse surfaces; the surroundings are much larger than the body.

## Tags

radiation, Stefan–Boltzmann, emissivity
-/

namespace Englib

namespace Radiation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Stefan–Boltzmann constant, W/(m² K⁴), rounded (CODATA 2018). -/
def stefanBoltzmann : ℚ := 5670374419 / 10 ^ 17

/-- Net heat lost by radiation (W). -/
def net (ε σ A T₁ T₂ : K) : K := ε * σ * A * (T₁ ^ 4 - T₂ ^ 4)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The radiation coefficient. -/
theorem net_factor (ε σ A T₁ T₂ : K) :
    net ε σ A T₁ T₂ = ε * σ * A * ((T₁ ^ 2 + T₂ ^ 2) * (T₁ + T₂)) * (T₁ - T₂) := by
  unfold net
  ring

/-- **Heat flows from hot to cold.** -/
theorem net_nonneg_iff {ε σ A T₁ T₂ : K} (hc : 0 < ε * σ * A) (h1 : 0 ≤ T₁) (h2 : 0 ≤ T₂) :
    0 ≤ net ε σ A T₁ T₂ ↔ T₂ ≤ T₁ := by
  unfold net
  rw [mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  exact pow_le_pow_iff_left₀ h2 h1 (by norm_num)

end Radiation

end Englib
