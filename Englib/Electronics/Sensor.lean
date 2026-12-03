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
# Measuring bridges

## Main definitions

* `Sensor.bridge`: voltage of a bridge of four resistors.

## Main statements

* `Sensor.bridge_eq_zero_iff`: **when the bridge reads zero**.
* `Sensor.bridge_small`: what it reads for a small change of one resistor.

## Implementation notes

Voltmeter that draws no current; resistors only.

## Tags

Wheatstone bridge, strain gauge
-/

namespace Englib

namespace Sensor

variable {K : Type} [Field K]

/-- Voltage between the middles of two branches `a, b` and `c, d`, fed by `E`. -/
def bridge (E a b c d : K) : K := E * (b / (a + b) - d / (c + d))

/-- **The bridge reads zero** exactly when the branches have the same ratio. -/
theorem bridge_eq_zero_iff {E a b c d : K} (hE : E ≠ 0) (h1 : a + b ≠ 0) (h2 : c + d ≠ 0) :
    bridge E a b c d = 0 ↔ b * c = d * a := by
  rw [bridge, mul_eq_zero, or_iff_right hE, sub_eq_zero, div_eq_div_iff h1 h2]
  constructor <;> intro h <;> linear_combination h

/-- **Reading** when one of four equal resistors `r` changes by the share `x`: close to `E x / 4`,
with a known error. -/
theorem bridge_small {E r x : K} (hr : r ≠ 0) (h2 : (2 : K) ≠ 0) (hx : 2 + x ≠ 0) :
    bridge E r (r * (1 + x)) r r = E * x / (2 * (2 + x)) := by
  have e1 : r + r * (1 + x) = r * (2 + x) := by ring
  have e2 : r + r = r * 2 := by ring
  rw [bridge, e1, e2]
  field_simp
  ring

end Sensor

end Englib
