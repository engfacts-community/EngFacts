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
# Electronic power converters

## Main definitions

* `Converter.IsBuck`, `Converter.IsBoost`: coil fed by a switch, in steady state.

## Main statements

* `Converter.IsBuck.output`, `IsBoost.output`: **voltage set by the share of time on**.
* `Converter.IsBuck.lt`, `IsBoost.gt`: one lowers the voltage, the other raises it.
* `Converter.ripple_le`: how much the current of the coil moves.

## Implementation notes

Ideal switches, current that never stops, voltage constant over a cycle.

## Tags

buck, boost, switching converter
-/

namespace Englib

namespace Converter

variable {K : Type} [Field K]

/-- Lowering converter: source `E`, output `V`, share of time on `d`. Over a cycle the voltage of
the coil cancels. -/
structure IsBuck (E V d : K) : Prop where
  /-- Balance of the coil. -/
  balance : d * (E - V) + (1 - d) * (-V) = 0

/-- **Output voltage.** -/
theorem IsBuck.output {E V d : K} (h : IsBuck E V d) : V = d * E := by
  linear_combination -h.balance

/-- It lowers the voltage. -/
theorem IsBuck.lt [LinearOrder K] [IsStrictOrderedRing K] {E V d : K} (h : IsBuck E V d)
    (hE : 0 < E) (hd : d < 1) : V < E := by
  rw [h.output]
  exact mul_lt_of_lt_one_left hE hd

/-- Raising converter. -/
structure IsBoost (E V d : K) : Prop where
  /-- Balance of the coil. -/
  balance : d * E + (1 - d) * (E - V) = 0

/-- **Output voltage.** -/
theorem IsBoost.output {E V d : K} (h : IsBoost E V d) (hd : 1 - d ≠ 0) : V = E / (1 - d) := by
  rw [eq_div_iff hd]
  linear_combination -h.balance

/-- It raises the voltage. -/
theorem IsBoost.gt [LinearOrder K] [IsStrictOrderedRing K] {E V d : K} (h : IsBoost E V d)
    (hE : 0 < E) (h0 : 0 < d) (h1 : d < 1) : E < V := by
  have hd : 0 < 1 - d := sub_pos.mpr h1
  rw [h.output hd.ne', lt_div_iff₀ hd]
  nlinarith [mul_pos hE h0]

/-- **Movement of the current** of a lowering converter over a cycle of length `T` with the coil
`L`: at most the one at half time on. -/
theorem ripple_le [LinearOrder K] [IsStrictOrderedRing K] {E T L d : K} (hE : 0 ≤ E)
    (hT : 0 ≤ T) (hL : 0 < L) : (E - d * E) / L * (d * T) ≤ E * T / (4 * L) := by
  have e : E * T / (4 * L) - (E - d * E) / L * (d * T) = E * T * (1 - 2 * d) ^ 2 / (4 * L) := by
    field_simp
    ring
  have : 0 ≤ E * T * (1 - 2 * d) ^ 2 / (4 * L) := by positivity
  linarith

end Converter

end Englib
