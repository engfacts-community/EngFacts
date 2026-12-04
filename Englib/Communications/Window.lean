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
# Keeping a data link busy (sliding window)

The sender may have `W` frames waiting for acknowledgement. `a` is the propagation time over the
time to send one frame.

## Main definitions

* `Window.utilization`: `min 1 (W / (1 + 2a))`.

## Main statements

* `Window.full_iff`: **the link is fully used exactly when `W ≥ 1 + 2a`**.
* `Window.stopAndWait`: with one frame (stop-and-wait) the use is `1 / (1 + 2a)`.

## Implementation notes

No errors, no retransmissions, acknowledgements of negligible size.

## Tags

sliding window, stop-and-wait, link utilization, data communications
-/

namespace Englib

namespace Window

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Share of the time the link sends data. -/
def utilization (W a : K) : K := min 1 (W / (1 + 2 * a))

/-- **The link is fully used exactly when the window holds `1 + 2a` frames.** -/
theorem full_iff {W a : K} (ha : 0 ≤ a) : utilization W a = 1 ↔ 1 + 2 * a ≤ W := by
  unfold utilization
  rw [min_eq_left_iff, le_div_iff₀ (by linarith), one_mul]

/-- Stop-and-wait. -/
theorem stopAndWait {a : K} (ha : 0 ≤ a) : utilization 1 a = 1 / (1 + 2 * a) := by
  unfold utilization
  exact min_eq_right ((div_le_one (by linarith)).mpr (by linarith))

end Window

end Englib
