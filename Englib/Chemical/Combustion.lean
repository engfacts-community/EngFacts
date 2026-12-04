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
# Burning a fuel in air

Complete combustion of one mole of a fuel `CₓHᵧO_z` with `n` times the air it needs.

## Main definitions

* `Combustion.oxygen`: moles of O₂ needed, `x + y/4 - z/2`.
* `Combustion.flue`: moles of CO₂, H₂O, O₂ and N₂ in the flue gas.

## Main statements

* `Combustion.oxygen_balance`, `Combustion.hydrogen_balance`, `Combustion.nitrogen_balance`:
  **every atom is accounted for**.
* `Combustion.o2_nonneg_iff`: oxygen is left over exactly when `n ≥ 1`.

## Implementation notes

`r` is the number of moles of N₂ per mole of O₂ in the air (about 3.76 for dry air); it is a
parameter. Complete combustion: no CO, no soot, no NOx.

## Tags

combustion, stoichiometry, excess air, flue gas
-/

namespace Englib

namespace Combustion

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Moles of O₂ to burn one mole of `CₓHᵧO_z` completely. -/
def oxygen (x y z : K) : K := x + y / 4 - z / 2

/-- Flue gas, moles per mole of fuel. -/
structure Flue (K : Type) where
  /-- Carbon dioxide. -/
  co2 : K
  /-- Water. -/
  h2o : K
  /-- Oxygen left over. -/
  o2 : K
  /-- Nitrogen. -/
  n2 : K

/-- Flue gas with `n` times the air needed and `r` moles of N₂ per mole of O₂ in the air. -/
def flue (x y z n r : K) : Flue K :=
  ⟨x, y / 2, (n - 1) * oxygen x y z, n * r * oxygen x y z⟩

/-- Oxygen atoms: in the fuel and the air = in the flue gas. -/
theorem oxygen_balance (x y z n r : K) :
    z + 2 * (n * oxygen x y z) =
      2 * (flue x y z n r).co2 + (flue x y z n r).h2o + 2 * (flue x y z n r).o2 := by
  simp only [flue, oxygen]
  ring

/-- Hydrogen atoms. -/
theorem hydrogen_balance (x y z n r : K) : y = 2 * (flue x y z n r).h2o := by
  simp only [flue]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Nitrogen: all of it from the air. -/
theorem nitrogen_balance (x y z n r : K) : (flue x y z n r).n2 = n * oxygen x y z * r := by
  simp only [flue]
  ring

/-- **Oxygen is left over exactly when at least the needed air is supplied.** -/
theorem o2_nonneg_iff {x y z n r : K} (h : 0 < oxygen x y z) :
    0 ≤ (flue x y z n r).o2 ↔ 1 ≤ n := by
  simp only [flue]
  constructor
  · intro h'
    by_contra hc
    have : (n - 1) * oxygen x y z < 0 := mul_neg_of_neg_of_pos (by linarith) h
    linarith
  · intro h'
    exact mul_nonneg (by linarith) h.le

end Combustion

end Englib
