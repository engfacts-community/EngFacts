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
# Energy payback time

Making a device costs the energy `Ein`; it then produces `Ey` a year.

## Main definitions

* `EnergyPayback.payback`: `Ein / Ey` years.
* `EnergyPayback.returnRatio`: energy returned on energy invested over a life of `N` years.

## Main statements

* `EnergyPayback.returnRatio_ge_one_iff`: **the device returns more than it cost exactly when it
  lasts at least its payback time**.

## Implementation notes

Constant yearly output; ageing and recycling are not included.

## Tags

energy payback, EROI, sustainable engineering, life cycle
-/

namespace Englib

namespace EnergyPayback

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Payback time (years): embodied energy `Ein`, yearly output `Ey`. -/
def payback (Ein Ey : K) : K := Ein / Ey

/-- Energy returned over energy invested in `N` years. -/
def returnRatio (Ein Ey N : K) : K := N * Ey / Ein

/-- **Returns more than it cost exactly when it lasts at least the payback time.** -/
theorem returnRatio_ge_one_iff {Ein Ey N : K} (hin : 0 < Ein) (hy : 0 < Ey) :
    1 ≤ returnRatio Ein Ey N ↔ payback Ein Ey ≤ N := by
  unfold returnRatio payback
  rw [one_le_div hin, div_le_iff₀ hy]

end EnergyPayback

end Englib
