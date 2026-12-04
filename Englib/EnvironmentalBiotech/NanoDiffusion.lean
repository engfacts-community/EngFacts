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
# Diffusion of nanoparticles

A particle of radius `r` in a fluid of viscosity `η` at the temperature `T` diffuses with
`D = kB T / (6 π η r)` (Stokes–Einstein). Measuring `D` (by light scattering) gives the size.

## Main definitions

* `NanoDiffusion.coeff`, `NanoDiffusion.radius`.

## Main statements

* `NanoDiffusion.coeff_half`: **half the size, twice the diffusion**.
* `NanoDiffusion.radius_coeff`: the size read from `D` is the true one.

## Implementation notes

Spheres, dilute, much larger than the fluid molecules.

## Tags

nanometrology, Stokes–Einstein, diffusion, dynamic light scattering
-/

namespace Englib

namespace NanoDiffusion



/-- Diffusion coefficient (m²/s). -/
noncomputable def coeff (kB T η r : ℝ) : ℝ := kB * T / (6 * Real.pi * η * r)

/-- Radius from a measured `D`. -/
noncomputable def radius (kB T η D : ℝ) : ℝ := kB * T / (6 * Real.pi * η * D)

/-- **Half the size, twice the diffusion.** -/
theorem coeff_half (kB T : ℝ) {η r : ℝ} (hη : η ≠ 0) (hr : r ≠ 0) :
    coeff kB T η (r / 2) = 2 * coeff kB T η r := by
  have := Real.pi_ne_zero
  unfold coeff
  field_simp

/-- The size read from `D` is the true one. -/
theorem radius_coeff {kB T η r : ℝ} (hk : kB ≠ 0) (hT : T ≠ 0) (hη : η ≠ 0) (hr : r ≠ 0) :
    radius kB T η (coeff kB T η r) = r := by
  have := Real.pi_ne_zero
  unfold radius coeff
  field_simp

end NanoDiffusion

end Englib
