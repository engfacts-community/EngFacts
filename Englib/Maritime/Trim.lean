/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trim of a ship

Loading or moving weights `w i` (t) at a lever `d i` (m, from the centre of flotation, positive
forward) changes the trim by `∑ wᵢ dᵢ / MCT` cm, where `MCT` is the moment to change trim by one cm
(t·m per cm, from the hydrostatic tables).

## Main definitions

* `Trim.change`: trim change `∑ wᵢ dᵢ / MCT` (cm).

## Main statements

* `Trim.zero_iff`: **no trim change exactly when the moments cancel**.
* `Trim.within_iff`: the change is within `t` exactly when `|∑ wᵢ dᵢ| ≤ t MCT`.

## Implementation notes

Small changes only: `MCT` and the centre of flotation are taken as constant.

## Tags

naval architecture, trim, stability
-/

namespace Englib

namespace Trim

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Trim change `∑ wᵢ dᵢ / MCT` (cm): weights `w` (t), levers `d` (m), `mct` (t·m per cm). -/
def change {n : ℕ} (w d : Fin n → K) (mct : K) : K := (∑ i, w i * d i) / mct

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **No trim change exactly when the moments cancel.** -/
theorem zero_iff {n : ℕ} {w d : Fin n → K} {mct : K} (h : mct ≠ 0) :
    change w d mct = 0 ↔ ∑ i, w i * d i = 0 := by
  unfold change
  rw [div_eq_zero_iff, or_iff_left h]

/-- The change is within `t` exactly when `|∑ wᵢ dᵢ| ≤ t MCT`. -/
theorem within_iff {n : ℕ} {w d : Fin n → K} {mct t : K} (h : 0 < mct) :
    |change w d mct| ≤ t ↔ |∑ i, w i * d i| ≤ t * mct := by
  unfold change
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]

end Trim

end Englib
