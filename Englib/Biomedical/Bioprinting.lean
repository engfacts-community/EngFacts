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
# Bioprinting through a needle

A bio-ink of viscosity `μ` flows at `Q` through a needle of length `L` and inner radius `r`
(Hagen–Poiseuille). Cells near the wall feel the wall shear stress, which can kill them.

## Main definitions

* `Bioprinting.pressure`: `8 μ L Q / (π r⁴)`.
* `Bioprinting.wallShear`: `4 μ Q / (π r³)`.

## Main statements

* `Bioprinting.pressure_half`, `Bioprinting.wallShear_half`: **half the radius, 16 times the
  pressure and 8 times the shear**.
* `Bioprinting.wallShear_eq`: the shear is `Δp r / (2 L)` (force balance).

## Implementation notes

Newtonian ink, laminar flow, long needle. Real bio-inks thin under shear (see `PowerLaw`).

## Tags

bioprinting, bio-ink, needle, shear stress, cell viability
-/

namespace Englib

namespace Bioprinting



/-- Pressure drop (Pa): viscosity `μ` (Pa s), length `L` (m), flow `Q` (m³/s), radius `r` (m). -/
noncomputable def pressure (μ L Q r : ℝ) : ℝ := 8 * μ * L * Q / (Real.pi * r ^ 4)

/-- Wall shear stress (Pa) felt by the cells. -/
noncomputable def wallShear (μ Q r : ℝ) : ℝ := 4 * μ * Q / (Real.pi * r ^ 3)

/-- **Half the radius, sixteen times the pressure.** -/
theorem pressure_half (μ L Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    pressure μ L Q (r / 2) = 16 * pressure μ L Q r := by
  have := Real.pi_ne_zero
  unfold pressure
  field_simp
  ring

/-- **Half the radius, eight times the shear on the cells.** -/
theorem wallShear_half (μ Q : ℝ) {r : ℝ} (hr : r ≠ 0) :
    wallShear μ Q (r / 2) = 8 * wallShear μ Q r := by
  have := Real.pi_ne_zero
  unfold wallShear
  field_simp
  ring

/-- The shear is the pressure drop times the radius over twice the length. -/
theorem wallShear_eq (μ Q : ℝ) {L r : ℝ} (hL : L ≠ 0) (hr : r ≠ 0) :
    wallShear μ Q r = pressure μ L Q r * r / (2 * L) := by
  have := Real.pi_ne_zero
  unfold wallShear pressure
  field_simp
  ring

end Bioprinting

end Englib
