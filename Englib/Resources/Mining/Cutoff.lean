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
# Cut-off grade

Rock with a grade `g` (metal per tonne) is worth processing when the metal recovered pays for the
cost.

## Main definitions

* `Cutoff.cutoff`: break-even grade `C / (P r)`.
* `Cutoff.profit`: profit per tonne `P r g - C`.
* `Cutoff.rock`: rock moved for an ore tonnage and a stripping ratio.

## Main statements

* `Cutoff.profit_nonneg_iff`: **a tonne pays exactly when its grade reaches the cut-off**.
* `Cutoff.cutoff_anti`: a higher price lowers the cut-off.

## Implementation notes

Break-even only: no time value of money, no capacity limits (Lane's method is not included).

## Tags

cut-off grade, mining, stripping ratio
-/

namespace Englib

namespace Cutoff

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Break-even grade: cost `C` per tonne, price `P` per unit of metal, recovery `r`. -/
def cutoff (C P r : K) : K := C / (P * r)

/-- Profit per tonne of a grade `g`. -/
def profit (C P r g : K) : K := P * r * g - C

/-- Rock moved: ore `O` and waste `σ O` for a stripping ratio `σ`. -/
def rock (O σ : K) : K := O * (1 + σ)

/-- **A tonne pays exactly when its grade reaches the cut-off.** -/
theorem profit_nonneg_iff {C P r g : K}
    (h : 0 < P * r) : 0 ≤ profit C P r g ↔ cutoff C P r ≤ g := by
  unfold profit cutoff
  rw [div_le_iff₀ h]
  constructor <;> intro h' <;> linarith

/-- A higher price lowers the cut-off. -/
theorem cutoff_anti {C P P' r : K} (hC : 0 ≤ C) (hr : 0 < r) (hP : 0 < P) (h : P ≤ P') :
    cutoff C P' r ≤ cutoff C P r :=
  div_le_div_of_nonneg_left hC (mul_pos hP hr) (mul_le_mul_of_nonneg_right h hr.le)

end Cutoff

end Englib
