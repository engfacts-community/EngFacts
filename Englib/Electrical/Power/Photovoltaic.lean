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
# Solar modules in a string

Modules in series add their voltages. On a cold morning the voltage of a silicon module rises, so a
string that is fine at 25 °C can exceed the limit of the inverter. `maxSeries` gives the most
modules that stay below the limit.

## Main definitions

* `Photovoltaic.voc`: open-circuit voltage at a temperature (linear temperature coefficient).
* `Photovoltaic.maxSeries`: most modules in one string.

## Main statements

* `Photovoltaic.maxSeries_safe`: **the string stays below the limit**.
* `Photovoltaic.maxSeries_max`: one more module would exceed it.
* `Photovoltaic.voc_anti`: colder means a higher voltage when the coefficient is negative.

## Implementation notes

The temperature coefficient `β` (1/K) and the reference temperature come from the datasheet. Light
level and ageing are not included; take the coldest cell temperature expected on site.

## Tags

photovoltaic, string sizing, open-circuit voltage
-/

namespace Englib

namespace Photovoltaic

/-- Open-circuit voltage (V) of a module at temperature `T`: `Voc (1 + β (T - Tref))`; `β` (1/K) is
negative for silicon. -/
def voc (Voc β Tref T : ℚ) : ℚ := Voc * (1 + β * (T - Tref))

/-- Most modules in one string: `⌊Vmax / v⌋`, for the voltage `v` of one module on the coldest day
and the limit `Vmax` of the inverter. -/
def maxSeries (Vmax v : ℚ) : ℕ := ⌊Vmax / v⌋₊

/-- **The string stays below the limit.** -/
theorem maxSeries_safe {Vmax v : ℚ} (hV : 0 ≤ Vmax) (hv : 0 < v) :
    (maxSeries Vmax v : ℚ) * v ≤ Vmax := by
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hV hv.le)) hv.le
  rwa [div_mul_cancel₀ _ hv.ne'] at h

/-- One more module would exceed the limit. -/
theorem maxSeries_max {Vmax v : ℚ} (hv : 0 < v) : Vmax < ((maxSeries Vmax v : ℚ) + 1) * v := by
  have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (Vmax / v)) hv
  rwa [div_mul_cancel₀ _ hv.ne'] at h

/-- **Colder, higher voltage** (for `β ≤ 0`). -/
theorem voc_anti {Voc β Tref T T' : ℚ} (hV : 0 ≤ Voc) (hβ : β ≤ 0) (h : T ≤ T') :
    voc Voc β Tref T' ≤ voc Voc β Tref T := by
  unfold voc
  have h1 : β * (T' - Tref) ≤ β * (T - Tref) := mul_le_mul_of_nonpos_left (by linarith) hβ
  have := mul_le_mul_of_nonneg_left (by linarith : 1 + β * (T' - Tref) ≤ 1 + β * (T - Tref)) hV
  linarith

end Photovoltaic

end Englib
