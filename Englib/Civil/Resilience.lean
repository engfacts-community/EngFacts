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
# Resilience of infrastructure

After an earthquake or a flood, a network (water, power, roads) loses a share `d` of its service
and recovers it in the time `T`. With a steady recovery, the service lost over the whole period is
the area of a triangle, `d T / 2` (the "resilience triangle").

## Main definitions

* `Resilience.loss`: `d T / 2`.

## Main statements

* `Resilience.loss_le`: the loss is at most `d T` (the service never back during `T`).
* `Resilience.loss_half`: **twice as fast a recovery, half the loss**.
* `Resilience.loss_mono`: a smaller drop or a faster recovery never loses more.

## Implementation notes

Steady (straight line) recovery. Real recoveries have stages; the area under the real curve is the
measure.

## Tags

complex civil systems, resilience, infrastructure, recovery
-/

namespace Englib

namespace Resilience

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Service lost (share of service times time). -/
def loss (d T : K) : K := d * T / 2

/-- The loss is at most `d T`. -/
theorem loss_le {d T : K} (h : 0 ≤ d * T) : loss d T ≤ d * T := by
  unfold loss
  linarith

/-- **Twice as fast a recovery, half the loss.** -/
theorem loss_half (d T : K) : loss d (T / 2) = loss d T / 2 := by
  unfold loss
  ring

/-- A smaller drop or a faster recovery never loses more. -/
theorem loss_mono {d d' T T' : K} (hd : 0 ≤ d) (hT : 0 ≤ T) (h₁ : d ≤ d') (h₂ : T ≤ T') :
    loss d T ≤ loss d' T' := by
  unfold loss
  have := mul_le_mul h₁ h₂ hT (hd.trans h₁)
  linarith

end Resilience

end Englib
