/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radio links

## Main definitions

* `Radio.received`: power received in free space.

## Main statements

* `Radio.received_far`: **twice as far, a quarter of the power**.
* `Radio.range`: farthest distance at which the signal is strong enough.
* `Radio.relay`: what relays bring.

## Implementation notes

Free space, far from the antennas: no ground, walls, rain nor noise model.

## Tags

radio, Friis, link budget, range
-/

namespace Englib

namespace Radio

variable {K : Type} [Field K]

/-- Power received at the distance `d`: `g` groups power sent, antennas and wavelength
(`P G G' (λ / 4π)²`). -/
def received (g d : K) : K := g / d ^ 2

/-- **`n` times as far, `n²` times less power.** -/
theorem received_far (g d n : K) : received g (n * d) = received g d / n ^ 2 := by
  rw [received, received, mul_pow, mul_comm, div_div]

/-- **Range**: the signal is at least `p` exactly up to the distance `r` with `p r² = g`. -/
theorem range [LinearOrder K] [IsStrictOrderedRing K] {g p d r : K} (hp : 0 < p) (hd : 0 < d)
    (hr : 0 < r) (hg : p * r ^ 2 = g) : p ≤ received g d ↔ d ≤ r := by
  rw [received, le_div_iff₀ (pow_pos hd 2), ← hg, mul_le_mul_iff_right₀ hp,
    pow_le_pow_iff_left₀ hd.le hr.le two_ne_zero]

/-- **Relays**: `n` equal hops need `n` times the power of one hop, `n` times less than the direct
link. -/
theorem relay {p d n : K} (hn : n ≠ 0) : n * (p * (d / n) ^ 2) = p * d ^ 2 / n := by
  field_simp

end Radio

end Englib
