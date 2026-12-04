/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Road load

On a level road a vehicle of mass `m` must overcome rolling resistance `f m g` and air drag `q v²`,
where `q = ½ ρ C_d A` (kg/m) is given as one input.

## Main definitions

* `RoadLoad.load`: `f m g + q v²` (N).
* `RoadLoad.power`: `load × v` (W).

## Main statements

* `RoadLoad.load_mono`: **the load grows with speed**.
* `RoadLoad.power_mono`: so does the power.

## Implementation notes

Level road, no wind, constant speed (no acceleration). The coefficients `f` and `q` come from tests.

## Tags

road load, drag, rolling resistance
-/

namespace Englib

namespace RoadLoad

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Road load `f m g + q v²` (N): rolling coefficient `f`, mass `m`, gravity `g`, drag `q`. -/
def load (f m g q v : K) : K := f * m * g + q * v ^ 2

/-- Power at the wheels `load × v` (W). -/
def power (f m g q v : K) : K := load f m g q v * v

/-- **The load grows with speed.** -/
theorem load_mono {f m g q v v' : K} (hq : 0 ≤ q) (h0 : 0 ≤ v) (h : v ≤ v') :
    load f m g q v ≤ load f m g q v' := by
  unfold load
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) hq]

/-- The power at the wheels grows with speed. -/
theorem power_mono {f m g q v v' : K} (hb : 0 ≤ f * m * g) (hq : 0 ≤ q) (h0 : 0 ≤ v)
    (h : v ≤ v') : power f m g q v ≤ power f m g q v' := by
  unfold power
  refine mul_le_mul (load_mono hq h0 h) h h0 ?_
  unfold load
  exact add_nonneg hb (mul_nonneg hq (sq_nonneg _))

end RoadLoad

end Englib
