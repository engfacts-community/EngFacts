/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Specific surface area

A powder of spheres of radius `r` and density `ρ` has the area `3 / (ρ r)` per mass. This is why
nanoparticles react so much faster than coarse powders.

## Main definitions

* `SurfaceArea.specific`: `3 / (ρ r)`.

## Main statements

* `SurfaceArea.specific_eq`: it is the area `4 π r²` over the mass `ρ 4/3 π r³`.
* `SurfaceArea.specific_half`: **half the size, twice the area**.

## Implementation notes

Smooth, equal, non-porous spheres.

## Tags

nanotechnology, specific surface area, particles
-/

namespace Englib

namespace SurfaceArea



/-- Area per mass. -/
noncomputable def specific (ρ r : ℝ) : ℝ := 3 / (ρ * r)

/-- It is the area of a sphere over its mass. -/
theorem specific_eq {ρ r : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) :
    4 * Real.pi * r ^ 2 / (ρ * (4 / 3 * Real.pi * r ^ 3)) = specific ρ r := by
  have := Real.pi_ne_zero
  unfold specific
  field_simp

/-- **Half the size, twice the area.** -/
theorem specific_half (ρ : ℝ) {r : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) :
    specific ρ (r / 2) = 2 * specific ρ r := by
  unfold specific
  field_simp

end SurfaceArea

end Englib
