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
# Passage time

A ship covers a distance `d` (nautical miles) at speed `v` through the water, with a current `c`
along the track (negative when against). It takes `d / (v + c)` hours.

## Main definitions

* `Passage.time`: `d / (v + c)`.

## Main statements

* `Passage.on_time_iff`: **within `T` hours exactly when `v ≥ d / T − c`**.
* `Passage.time_anti`: faster, sooner.

## Implementation notes

Current along the track only; a cross current also needs a heading correction.

## Tags

passage planning, current, navigation
-/

namespace Englib

namespace Passage

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Passage time `d / (v + c)` (h). -/
def time (d v c : K) : K := d / (v + c)

/-- **Within `T` hours exactly when `d / T − c ≤ v`.** -/
theorem on_time_iff {d v c T : K} (hs : 0 < v + c) (hT : 0 < T) :
    time d v c ≤ T ↔ d / T - c ≤ v := by
  unfold time
  rw [div_le_iff₀ hs, sub_le_iff_le_add, div_le_iff₀ hT]
  constructor <;> intro h <;> linarith

/-- Faster, sooner. -/
theorem time_anti {d v v' c : K} (hd : 0 ≤ d) (hs : 0 < v + c) (h : v ≤ v') :
    time d v' c ≤ time d v c := by
  unfold time
  exact div_le_div_of_nonneg_left hd hs (by linarith)

end Passage

end Englib
