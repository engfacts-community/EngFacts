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
# Maximum power transfer

A source of voltage `V` with an internal resistance `r` feeds a load `R`.

## Main definitions

* `MaxPower.power`: power in the load, `V² R / (r + R)²`.
* `MaxPower.efficiency`: share of the power that reaches the load, `R / (r + R)`.

## Main statements

* `MaxPower.power_le`: **the load never gets more than `V² / (4 r)`**.
* `MaxPower.power_matched`: it gets exactly that when `R = r`.
* `MaxPower.efficiency_matched`: and then only half of the power reaches the load.

## Implementation notes

Direct current, or alternating current with resistances only (no reactance).

## Tags

maximum power transfer, Thevenin, matching
-/

namespace Englib

namespace MaxPower

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Power in the load (W) for a source voltage `V` (V), source resistance `r` and load `R` (Ω). -/
def power (V r R : K) : K := V ^ 2 * R / (r + R) ^ 2

/-- Share of the power of the source that reaches the load. -/
def efficiency (r R : K) : K := R / (r + R)

/-- **The load never gets more than `V² / (4 r)`.** -/
theorem power_le {V r R : K} (hr : 0 < r) (hR : 0 ≤ R) : power V r R ≤ V ^ 2 / (4 * r) := by
  unfold power
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg V) (sq_nonneg (r - R))]

/-- **A load equal to the source gets the most.** -/
theorem power_matched {V r : K} (hr : r ≠ 0) : power V r r = V ^ 2 / (4 * r) := by
  unfold power
  field_simp
  ring

/-- With a matched load, only half of the power reaches it. -/
theorem efficiency_matched {r : K} (hr : 0 < r) : efficiency r r = 1 / 2 := by
  unfold efficiency
  have : r + r ≠ 0 := (by linarith : (0 : K) < r + r).ne'
  field_simp
  ring

end MaxPower

end Englib
