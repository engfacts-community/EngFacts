/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How far an aircraft flies (Breguet range)

In cruise at speed `V`, with a lift-to-drag ratio `L/D` and a fuel consumption `c` (per second, per
unit of thrust), an aircraft going from weight `W₀` to `W₁` flies `(V / c) (L/D) log(W₀ / W₁)`.

## Main definitions

* `Range.distance`: the Breguet range.

## Main statements

* `Range.distance_nonneg`: burning fuel never gives a negative range.
* `Range.distance_mono`: **more fuel burnt (lower final weight), more range**.
* `Range.distance_fuel`: ending at `W₀ / exp(R c / (V L/D))` gives exactly the range `R`.

## Implementation notes

Constant speed, `L/D` and `c` during the cruise; climb, descent and reserves are not included.

## Tags

Breguet, range, aircraft performance
-/

namespace Englib

namespace Range

/-- Range (m): speed `V` (m/s), fuel consumption `c` (1/s), lift-to-drag ratio `LD`, start and
end weights `W₀`, `W₁`. -/
noncomputable def distance (V c LD W₀ W₁ : ℝ) : ℝ := V / c * LD * Real.log (W₀ / W₁)

/-- Burning fuel never gives a negative range. -/
theorem distance_nonneg {V c LD W₀ W₁ : ℝ} (hV : 0 ≤ V) (hc : 0 ≤ c) (hLD : 0 ≤ LD) (h1 : 0 < W₁)
    (h : W₁ ≤ W₀) : 0 ≤ distance V c LD W₀ W₁ :=
  mul_nonneg (mul_nonneg (div_nonneg hV hc) hLD) (Real.log_nonneg ((one_le_div h1).mpr h))

/-- **More fuel burnt, more range.** -/
theorem distance_mono {V c LD W₀ W₁ W₁' : ℝ} (hk : 0 ≤ V / c * LD) (h0 : 0 < W₀) (h1 : 0 < W₁')
    (h : W₁' ≤ W₁) : distance V c LD W₀ W₁ ≤ distance V c LD W₀ W₁' :=
  mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos h0 (by linarith)) (div_le_div_of_nonneg_left h0.le h1 h)) hk

/-- Ending at `W₀ / exp(R c / (V LD))` gives exactly the range `R`. -/
theorem distance_fuel {V c LD W₀ : ℝ} (hV : V ≠ 0) (hc : c ≠ 0) (hLD : LD ≠ 0) (h0 : W₀ ≠ 0)
    (R : ℝ) : distance V c LD W₀ (W₀ / Real.exp (R * c / (V * LD))) = R := by
  unfold distance
  rw [div_div_cancel₀ h0, Real.log_exp]
  field_simp

end Range

end Englib
