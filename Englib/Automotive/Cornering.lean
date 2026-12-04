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
# Cars in a curve

## Main definitions

* `Cornering.Grips`: the tyres hold in a flat curve; `Cornering.Upright`: the car does not tip.

## Main statements

* `Cornering.Grips.wider`: a wider curve also holds.
* `Cornering.upright_of_grips`: **a car with a low centre of mass slides before it tips**.

## Implementation notes

Flat curve, steady speed, rigid car: no springs, no bank, no wind.

## Tags

curve, skid, rollover
-/

namespace Englib

namespace Cornering

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The tyres hold at the speed `v` in a curve of radius `r`: grip `μ`, gravity `g`. -/
def Grips (μ g r v : K) : Prop := v ^ 2 ≤ μ * g * r

/-- The car does not tip: centre of mass at the height `h`, wheels `b` apart. -/
def Upright (g r b h v : K) : Prop := v ^ 2 * h ≤ g * r * (b / 2)

/-- **A wider curve also holds.** -/
theorem Grips.wider {μ g r r' v : K} (h : Grips μ g r v) (hμ : 0 ≤ μ * g) (hr : r ≤ r') :
    Grips μ g r' v :=
  le_trans h (mul_le_mul_of_nonneg_left hr hμ)

/-- **A car with a low centre of mass slides before it tips**: `μ h ≤ b / 2`. -/
theorem upright_of_grips {μ g r b h v : K} (H : Grips μ g r v) (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hh : 0 ≤ h) (hμ : μ * h ≤ b / 2) : Upright g r b h v := by
  have a : v ^ 2 * h ≤ μ * g * r * h := mul_le_mul_of_nonneg_right H hh
  have b' := mul_le_mul_of_nonneg_left hμ (mul_nonneg hg hr)
  have e : μ * g * r * h = g * r * (μ * h) := by ring
  unfold Upright
  linarith

end Cornering

end Englib
