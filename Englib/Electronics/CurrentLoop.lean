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
# Current loops (4–20 mA)

Industrial sensors send a value as a current between a "live zero" `I₀` and a full scale `I₁`,
commonly 4 mA and 20 mA (IEC 60381-1). A current below the live zero means a fault, such as a broken
wire.

## Main definitions

* `CurrentLoop.toCurrent`, `CurrentLoop.toValue`: the linear scaling both ways.
* `CurrentLoop.maxLoad`: largest loop resistance for a supply.

## Main statements

* `CurrentLoop.toValue_toCurrent`: **reading back gives the value sent**.
* `CurrentLoop.below_range`: **a current below the live zero reads below the range**.
* `CurrentLoop.drop_le`: with a resistance up to `maxLoad`, the transmitter keeps its minimum
  voltage.

## Implementation notes

`I₀`, `I₁` are parameters; `liveZero` and `fullScale` hold the common values.

## Tags

4-20 mA, current loop, instrumentation, scaling
-/

namespace Englib

namespace CurrentLoop

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Common live zero, mA. -/
def liveZero : ℚ := 4

/-- Common full scale, mA. -/
def fullScale : ℚ := 20

/-- Current (mA) sent for a value `x` on a range `x₀ … x₁`. -/
def toCurrent (I₀ I₁ x₀ x₁ x : K) : K := I₀ + (x - x₀) / (x₁ - x₀) * (I₁ - I₀)

/-- Value read from a current `I`. -/
def toValue (I₀ I₁ x₀ x₁ I : K) : K := x₀ + (I - I₀) / (I₁ - I₀) * (x₁ - x₀)

/-- Largest loop resistance (kΩ, with mA and V): supply `Vs`, minimum transmitter voltage `Vmin`. -/
def maxLoad (Vs Vmin I₁ : K) : K := (Vs - Vmin) / I₁

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Reading back gives the value sent.** -/
theorem toValue_toCurrent {I₀ I₁ x₀ x₁ : K} (hI : I₁ ≠ I₀) (hx : x₁ ≠ x₀) (x : K) :
    toValue I₀ I₁ x₀ x₁ (toCurrent I₀ I₁ x₀ x₁ x) = x := by
  have a : I₁ - I₀ ≠ 0 := sub_ne_zero.mpr hI
  have b : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  unfold toValue toCurrent
  field_simp
  ring

/-- **A current below the live zero reads below the range.** -/
theorem below_range {I₀ I₁ x₀ x₁ I : K} (hI : I₀ < I₁) (hx : x₀ < x₁) (h : I < I₀) :
    toValue I₀ I₁ x₀ x₁ I < x₀ := by
  unfold toValue
  have : (I - I₀) / (I₁ - I₀) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

/-- With a loop resistance up to `maxLoad`, the drop at full current leaves the transmitter its
minimum voltage. -/
theorem drop_le {Vs Vmin I₁ R : K} (hI : 0 < I₁) (hR : R ≤ maxLoad Vs Vmin I₁) :
    R * I₁ ≤ Vs - Vmin := by
  unfold maxLoad at hR
  rwa [le_div_iff₀ hI] at hR

end CurrentLoop

end Englib
