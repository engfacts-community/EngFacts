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
# Engine efficiency and fuel use

Engines are rated by their specific fuel consumption `b` (grams of fuel per kWh of work).

## Main definitions

* `FuelUse.kJPerkWh`: 3600 kJ in one kWh.
* `FuelUse.efficiency`: `3600 / (b H)` for a heating value `H` (MJ/kg).
* `FuelUse.perDistance`: fuel per km at a power `P` (kW) and a speed `v` (km/h).

## Main statements

* `FuelUse.efficiency_mul`: **efficiency × consumption × heating value = 3600**.
* `FuelUse.efficiency_anti`: lower consumption, higher efficiency.

## Tags

BSFC, engine efficiency, fuel consumption
-/

namespace Englib

namespace FuelUse

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- kJ in one kWh. -/
def kJPerkWh : ℚ := 3600

/-- Efficiency: consumption `b` (g/kWh), heating value `H` (MJ/kg, that is kJ/g). -/
def efficiency (b H : K) : K := 3600 / (b * H)

/-- Fuel per distance (g/km): consumption `b` (g/kWh), power `P` (kW), speed `v` (km/h). -/
def perDistance (b P v : K) : K := b * P / v

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Efficiency × consumption × heating value = 3600.** -/
theorem efficiency_mul {b H : K} (hb : b ≠ 0) (hH : H ≠ 0) : efficiency b H * b * H = 3600 := by
  unfold efficiency
  field_simp

/-- Lower consumption, higher efficiency. -/
theorem efficiency_anti {b b' H : K} (hb : 0 < b) (hH : 0 < H) (h : b ≤ b') :
    efficiency b' H ≤ efficiency b H :=
  div_le_div_of_nonneg_left (by norm_num) (mul_pos hb hH) (mul_le_mul_of_nonneg_right h hH.le)

end FuelUse

end Englib
