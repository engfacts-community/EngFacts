/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Use of fissile fuel at constant power

## Main definitions

* `Nuclear.FuelUse`: fissile stock, consumption and conversion ratio.

## Main statements

* `Nuclear.FuelUse.enough_iff`: the stock stays above a minimum exactly up to
  the cycle length.
* `Nuclear.FuelUse.stock_mono`: with a conversion ratio of at least one, the
  stock does not fall (breeding).
* `Nuclear.FuelUse.energy_eq`: energy is power times time, and the fissile
  consumed is proportional to it.

## Implementation notes

Constant power and constant conversion ratio: first-order planning only. Real
cores change composition and spectrum, and are limited by reactivity.

## Tags

nuclear engineering, fuel cycle, conversion ratio, breeding
-/

namespace EngFacts

namespace Nuclear

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Fissile fuel use. -/
structure FuelUse (K : Type) where
  /-- Fissile stock at the start. -/
  initial : K
  /-- Fissile consumed per unit energy. -/
  perEnergy : K
  /-- Fissile made per fissile consumed. -/
  conversion : K
  /-- Power. -/
  power : K

namespace FuelUse

variable (u : FuelUse K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Net loss of fissile per unit time. -/
def netRate : K := (1 - u.conversion) * (u.perEnergy * u.power)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Fissile stock at time `t`. -/
def stock (t : K) : K := u.initial - u.netRate * t

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Time until the stock reaches `minimum`. -/
def cycleLength (minimum : K) : K := (u.initial - minimum) / u.netRate

/-- **The stock is enough exactly up to the cycle length.** -/
theorem enough_iff {minimum t : K} (h : 0 < u.netRate) :
    minimum ≤ u.stock t ↔ t ≤ u.cycleLength minimum := by
  rw [cycleLength, le_div_iff₀ h, stock]
  constructor <;> intro h' <;> linarith

/-- A positive net rate means converting less than one for one. -/
theorem netRate_pos (hc : u.conversion < 1) (he : 0 < u.perEnergy) (hP : 0 < u.power) :
    0 < u.netRate := mul_pos (sub_pos.mpr hc) (mul_pos he hP)

/-- Better conversion, smaller loss. -/
theorem netRate_le {v : FuelUse K} (hc : u.conversion ≤ v.conversion)
    (he : v.perEnergy = u.perEnergy) (hP : v.power = u.power)
    (h : 0 ≤ u.perEnergy * u.power) : v.netRate ≤ u.netRate := by
  unfold netRate
  rw [he, hP]
  exact mul_le_mul_of_nonneg_right (by linarith) h

/-- Breeding: the stock does not fall. -/
theorem stock_mono (hc : 1 ≤ u.conversion) (h : 0 ≤ u.perEnergy * u.power) : Monotone u.stock := by
  intro s t hst
  have hn : u.netRate ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h
  have := mul_le_mul_of_nonpos_left hst hn
  unfold stock
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Fissile lost is the net share of what the energy `power * t` needs. -/
theorem energy_eq (t : K) :
    u.initial - u.stock t = (1 - u.conversion) * (u.perEnergy * (u.power * t)) := by
  unfold stock netRate
  ring

end FuelUse

end Nuclear

end EngFacts
