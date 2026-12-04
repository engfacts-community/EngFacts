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
# Packing of grains

A heap of grains has porosity `n` (voids over total volume) and void ratio `e = n / (1 − n)`
(voids over solids). Its bulk density is `ρₛ (1 − n)`, where `ρₛ` is the density of the grains.

## Main definitions

* `Packing.voidRatio`: `n / (1 − n)`.
* `Packing.bulk`: bulk density `ρₛ (1 − n)`.

## Main statements

* `Packing.porosity_eq`: **`n = e / (1 + e)`**.
* `Packing.bulk_le`: the bulk density is at most the grain density.

## Implementation notes

Dry grains: the voids hold air only.

## Tags

granular mechanics, porosity, void ratio, bulk density
-/

namespace Englib

namespace Packing

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Void ratio `n / (1 − n)` from the porosity `n`. -/
def voidRatio (n : K) : K := n / (1 - n)

/-- Bulk density `ρₛ (1 − n)`. -/
def bulk (ρs n : K) : K := ρs * (1 - n)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The porosity back from the void ratio: `n = e / (1 + e)`.** -/
theorem porosity_eq {n : K} (h : n ≠ 1) : voidRatio n / (1 + voidRatio n) = n := by
  unfold voidRatio
  have h' : 1 - n ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

/-- The bulk density is at most the density of the grains. -/
theorem bulk_le {ρs n : K} (hρ : 0 ≤ ρs) (hn : 0 ≤ n) : bulk ρs n ≤ ρs := by
  unfold bulk
  exact mul_le_of_le_one_right hρ (by linarith)

end Packing

end Englib
