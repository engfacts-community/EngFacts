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
# Stretchable conductors

A wearable sensor uses a conductor that keeps its volume when stretched: the length grows `s`
times and the cross-section shrinks `s` times, so the resistance grows `s²` times.

## Main definitions

* `Stretchable.resistance`: `R₀ s²`.

## Main statements

* `Stretchable.resistance_eq`: **the formula follows from `ρ L / A`**.
* `Stretchable.gauge`: with `s = 1 + ε`, the gauge factor is `2 + ε` (2 for small strains).
* `Stretchable.resistance_mono`: more stretch, more resistance.

## Implementation notes

Constant resistivity; real composites also change their resistivity.

## Tags

wearable materials, stretchable electronics, strain sensor, gauge factor
-/

namespace Englib

namespace Stretchable

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Resistance when stretched `s` times. -/
def resistance (R₀ s : K) : K := R₀ * s ^ 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The formula follows from `ρ L / A`.** -/
theorem resistance_eq (ρ L : K) {A s : K} (hA : A ≠ 0) (hs : s ≠ 0) :
    ρ * (L * s) / (A / s) = resistance (ρ * L / A) s := by
  unfold resistance
  field_simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The gauge factor is `2 + ε`. -/
theorem gauge {R₀ ε : K} (hR : R₀ ≠ 0) (hε : ε ≠ 0) :
    (resistance R₀ (1 + ε) - R₀) / (R₀ * ε) = 2 + ε := by
  unfold resistance
  field_simp
  ring

/-- More stretch, more resistance. -/
theorem resistance_mono {R₀ s s' : K} (hR : 0 ≤ R₀) (hs : 0 ≤ s) (h : s ≤ s') :
    resistance R₀ s ≤ resistance R₀ s' :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h 2) hR

end Stretchable

end Englib
