/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analogue-to-digital converters

## Main definitions

* `Quantizer.lsb`: step of a `b`-bit converter over a full scale `F`.
* `Quantizer.code`: output code, rounded down.

## Main statements

* `Quantizer.error_bounds`: **the error is between zero and one step**.
* `Quantizer.lsb_succ`: one more bit halves the step.

## Implementation notes

Ideal converter: no noise, offset or nonlinearity, and the input stays within the range (no
clipping).

## Tags

ADC, quantization, resolution
-/

namespace Englib

namespace Quantizer

/-- Step (V) of a `b`-bit converter over a full scale `F` (V). -/
def lsb (F : ℚ) (b : ℕ) : ℚ := F / 2 ^ b

/-- Output code for an input `V` with a step `q`. -/
def code (V q : ℚ) : ℤ := ⌊V / q⌋

/-- **The error is between zero and one step.** -/
theorem error_bounds {V q : ℚ} (hq : 0 < q) :
    0 ≤ V - code V q * q ∧ V - code V q * q < q := by
  unfold code
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (V / q)) hq.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (V / q)) hq
  rw [div_mul_cancel₀ _ hq.ne'] at h1 h2
  constructor <;> linarith

/-- One more bit halves the step. -/
theorem lsb_succ (F : ℚ) (b : ℕ) : lsb F (b + 1) = lsb F b / 2 := by
  unfold lsb
  rw [pow_succ]
  field_simp

end Quantizer

end Englib
