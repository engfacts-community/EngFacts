/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heat cycle of a power plant

## Main definitions

* `Thermal.HeatCycle`: heat from the source, heat rejected, temperatures.

## Main statements

* `Thermal.HeatCycle.efficiency_le_carnot`: **no cycle beats Carnot**.
* `Thermal.HeatCycle.rejected_eq`: heat for the river, sea or tower.
* `Thermal.coolingFlow_balance`: water flow needed for a given warming.

## Implementation notes

Steady state. The second law enters as the hypothesis `clausius`, with one
temperature for each side. Temperatures are absolute (kelvin).

## Tags

power plant, steam cycle, efficiency, Carnot, condenser
-/

namespace EngFacts

namespace Thermal

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A heat cycle in steady state. -/
structure HeatCycle (K : Type) [Field K] [LinearOrder K] where
  /-- Heat power taken from the source. -/
  heat : K
  /-- Heat power rejected. -/
  rejected : K
  /-- Temperature of the source. -/
  hot : K
  /-- Temperature of the sink. -/
  cold : K
  /-- Heat is taken. -/
  heat_pos : 0 < heat
  /-- Absolute temperature. -/
  hot_pos : 0 < hot
  /-- Absolute temperature. -/
  cold_pos : 0 < cold
  /-- Second law. -/
  clausius : heat / hot ≤ rejected / cold

namespace HeatCycle

variable (c : HeatCycle K)

/-- Work power (first law). -/
def work : K := c.heat - c.rejected

/-- Efficiency. -/
def efficiency : K := c.work / c.heat

/-- **No cycle beats Carnot.** -/
theorem efficiency_le_carnot : c.efficiency ≤ 1 - c.cold / c.hot := by
  have h := c.clausius
  rw [div_le_div_iff₀ c.hot_pos c.cold_pos] at h
  have e : 1 - c.cold / c.hot = (c.hot - c.cold) / c.hot := by
    rw [sub_div, div_self c.hot_pos.ne']
  rw [efficiency, work, e, div_le_div_iff₀ c.heat_pos c.hot_pos]
  linarith

omit [IsStrictOrderedRing K] in
/-- Heat rejected, from the efficiency. -/
theorem rejected_eq : c.rejected = c.heat * (1 - c.efficiency) := by
  have := c.heat_pos.ne'
  unfold efficiency work
  field_simp
  ring

end HeatCycle

/-- Water flow that takes the heat `Q` with a warming `dT`. -/
def coolingFlow (Q heatCapacity dT : K) : K := Q / (heatCapacity * dT)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- This flow takes exactly the heat. -/
theorem coolingFlow_balance {Q cp dT : K} (hc : cp ≠ 0) (hT : dT ≠ 0) :
    coolingFlow Q cp dT * cp * dT = Q := by
  unfold coolingFlow
  field_simp

/-- More flow, less warming: above the needed flow the warming limit holds. -/
theorem warming_le {Q cp dT m : K} (hc : 0 < cp) (hT : 0 < dT) (hm : 0 < m)
    (h : coolingFlow Q cp dT ≤ m) : Q / (m * cp) ≤ dT := by
  rw [coolingFlow, div_le_iff₀ (mul_pos hc hT)] at h
  rw [div_le_iff₀ (mul_pos hm hc)]
  linarith

end Thermal

end EngFacts
