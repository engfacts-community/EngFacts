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
# Depreciation of assets

## Main definitions

* `Depreciation.straight`: straight line from the cost `C` to the salvage value `S` over `N` years.
* `Depreciation.declining`: declining balance `C (1 - r)ᵗ`.

## Main statements

* `Depreciation.straight_zero`, `Depreciation.straight_end`: starts at the cost, ends at the
  salvage value.
* `Depreciation.declining_pos`: **declining balance never reaches zero**.
* `Depreciation.declining_succ_le`: it never rises.

## Implementation notes

Accounting rules (tax lives, rates) depend on the country and are data, not part of this model.

## Tags

depreciation, asset management, book value
-/

namespace Englib

namespace Depreciation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Book value after `t` years, straight line: cost `C`, salvage value `S`, life `N`. -/
def straight (C S N t : K) : K := C - (C - S) * t / N

/-- Book value after `t` years, declining balance at a rate `r` per year. -/
def declining (C r : K) (t : ℕ) : K := C * (1 - r) ^ t

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Starts at the cost. -/
theorem straight_zero (C S N : K) : straight C S N 0 = C := by
  simp [straight]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Ends at the salvage value. -/
theorem straight_end {C S N : K} (hN : N ≠ 0) : straight C S N N = S := by
  unfold straight
  field_simp
  ring

/-- **Declining balance never reaches zero.** -/
theorem declining_pos {C r : K} (hC : 0 < C) (hr : r < 1) (t : ℕ) : 0 < declining C r t :=
  mul_pos hC (pow_pos (by linarith) t)

/-- Declining balance never rises. -/
theorem declining_succ_le {C r : K} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 1) (t : ℕ) :
    declining C r (t + 1) ≤ declining C r t := by
  unfold declining
  rw [pow_succ, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg (by linarith) t)) (by linarith)

end Depreciation

end Englib
