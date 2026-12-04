/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Printing in layers

## Main definitions

* `Additive.layers`: number of layers `⌈h / t⌉` for a height `h` and a layer thickness `t`.
* `Additive.buildTime`: layers times the time per layer.

## Main statements

* `Additive.layers_cover`: **the layers cover the part**.
* `Additive.layers_tight`: with less than one layer to spare.
* `Additive.layers_anti`: thinner layers, more layers.

## Implementation notes

Constant time per layer; recoating and cooling are inside that time.

## Tags

additive manufacturing, 3D printing, layer, build time
-/

namespace Englib

namespace Additive

/-- Number of layers for a part of height `h` and a layer thickness `t`. -/
def layers (h t : ℚ) : ℕ := ⌈h / t⌉₊

/-- Build time: layers times the time `τ` per layer. -/
def buildTime (h t τ : ℚ) : ℚ := layers h t * τ

/-- **The layers cover the part.** -/
theorem layers_cover {h t : ℚ} (ht : 0 < t) : h ≤ layers h t * t := by
  have := mul_le_mul_of_nonneg_right (Nat.le_ceil (h / t)) ht.le
  rwa [div_mul_cancel₀ _ ht.ne'] at this

/-- Less than one layer to spare. -/
theorem layers_tight {h t : ℚ} (hh : 0 ≤ h) (ht : 0 < t) : (layers h t : ℚ) * t < h + t := by
  have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hh ht.le)) ht
  rwa [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at this

/-- Thinner layers, more layers. -/
theorem layers_anti {h t t' : ℚ} (hh : 0 ≤ h) (ht' : 0 < t') (h' : t' ≤ t) :
    layers h t ≤ layers h t' :=
  Nat.ceil_mono (div_le_div_of_nonneg_left hh ht' h')

end Additive

end Englib
