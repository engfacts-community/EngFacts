/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportions of a concrete mix

A batch is made of masses `m i` of ingredients (cement, water, sand, gravel) of densities `ρ i`,
plus
entrapped air. Its volume is the sum of the absolute volumes.

## Main definitions

* `ConcreteMix.volume`: `∑ m i / ρ i + air`.
* `ConcreteMix.wc`: water–cement ratio.

## Main statements

* `ConcreteMix.volume_scale`: **`s` times every ingredient, `s` times the volume** (without air).
* `ConcreteMix.wc_scale`: and the same water–cement ratio.

## Implementation notes

The strength for a water–cement ratio comes from tests or tables; it is not part of this model.

## Tags

concrete, mix design, absolute volume, water–cement ratio
-/

namespace Englib

namespace ConcreteMix

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Volume (m³): masses `m` (kg), densities `ρ` (kg/m³), air volume `air` (m³). -/
def volume {ι : Type} [Fintype ι] (m ρ : ι → K) (air : K) : K := ∑ i, m i / ρ i + air

/-- Water–cement ratio. -/
def wc (water cement : K) : K := water / cement

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **`s` times every ingredient, `s` times the volume.** -/
theorem volume_scale {ι : Type} [Fintype ι] (s : K) (m ρ : ι → K) :
    volume (fun i => s * m i) ρ 0 = s * volume m ρ 0 := by
  simp only [volume, add_zero, mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The same water–cement ratio. -/
theorem wc_scale {s : K} (hs : s ≠ 0) (w c : K) : wc (s * w) (s * c) = wc w c := by
  unfold wc
  rw [mul_div_mul_left _ _ hs]

end ConcreteMix

end Englib
