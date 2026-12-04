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
# Water for a camp or a village

Planning a water supply for `n` people with `q` litres per person per day. Humanitarian guidance
(for example the Sphere Handbook, 2018) gives values for `q` and for the number of people per tap;
they are parameters here.

## Main definitions

* `WaterSupply.demand`: `n q` litres per day.
* `WaterSupply.autonomy`: days a tank of `V` litres lasts.
* `WaterSupply.taps`: taps needed, `⌈n / k⌉` for `k` people per tap.

## Main statements

* `WaterSupply.autonomy_mul`: the tank holds the demand of `autonomy` days.
* `WaterSupply.taps_enough`: **the taps planned serve everybody**.

## Tags

humanitarian engineering, water supply, WASH
-/

namespace Englib

namespace WaterSupply

/-- Water demand (L/day): people `n`, litres per person per day `q`. -/
def demand (n q : ℚ) : ℚ := n * q

/-- Days a tank of `V` litres lasts without refilling. -/
def autonomy (V n q : ℚ) : ℚ := V / demand n q

/-- Taps needed for `n` people with `k` people per tap. -/
def taps (n k : ℚ) : ℕ := ⌈n / k⌉₊

/-- The tank holds the demand of `autonomy` days. -/
theorem autonomy_mul {V n q : ℚ} (h : demand n q ≠ 0) : autonomy V n q * demand n q = V := by
  unfold autonomy
  field_simp

/-- **The taps planned serve everybody.** -/
theorem taps_enough {n k : ℚ} (hk : 0 < k) : n ≤ taps n k * k := by
  have := mul_le_mul_of_nonneg_right (Nat.le_ceil (n / k)) hk.le
  rwa [div_mul_cancel₀ _ hk.ne'] at this

end WaterSupply

end Englib
