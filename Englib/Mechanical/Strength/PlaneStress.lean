/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane stress

## Main definitions

* `Strength.PlaneStress`: two normal stresses and a shear stress.
* `Strength.PlaneStress.normal`, `shear`: stresses on a plane turned by an angle.
* `Strength.PlaneStress.misesSq`: square of the von Mises stress.

## Main statements

* `Strength.PlaneStress.mohr`: **Mohr's circle**.
* `Strength.PlaneStress.normal_le`: the first principal stress is the largest.
* `Strength.PlaneStress.abs_shear_le`: the radius of the circle bounds the shear stress.
* `Strength.PlaneStress.misesSq_turn`: von Mises does not depend on the axes.
* `Strength.PlaneStress.sq_normal_le`: the von Mises check bounds the normal stress by `4/3`.

## Implementation notes

Stresses at one point, no stress out of the plane. Yield criteria are models: von Mises suits
ductile metals, not brittle materials.

## Tags

plane stress, Mohr circle, principal stress, von Mises
-/

namespace Englib

namespace Strength

open Real

/-- Stresses at a point of a thin plate. -/
structure PlaneStress where
  /-- Normal stress along `x`. -/
  x : ℝ
  /-- Normal stress along `y`. -/
  y : ℝ
  /-- Shear stress. -/
  t : ℝ

namespace PlaneStress

variable (s : PlaneStress)

/-- Normal stress on the plane turned by `θ`. -/
noncomputable def normal (θ : ℝ) : ℝ :=
  s.x * cos θ ^ 2 + s.y * sin θ ^ 2 + 2 * s.t * (sin θ * cos θ)

/-- Shear stress on the plane turned by `θ`. -/
noncomputable def shear (θ : ℝ) : ℝ :=
  (s.y - s.x) * (sin θ * cos θ) + s.t * (cos θ ^ 2 - sin θ ^ 2)

/-- Centre of Mohr's circle. -/
noncomputable def centre : ℝ := (s.x + s.y) / 2

/-- Squared radius of Mohr's circle. -/
noncomputable def radiusSq : ℝ := ((s.x - s.y) / 2) ^ 2 + s.t ^ 2

/-- First principal stress. -/
noncomputable def principal : ℝ := s.centre + √s.radiusSq

/-- Squared von Mises stress. -/
def misesSq : ℝ := s.x ^ 2 - s.x * s.y + s.y ^ 2 + 3 * s.t ^ 2

theorem radiusSq_nonneg : 0 ≤ s.radiusSq := by
  unfold radiusSq
  positivity

/-- **Mohr's circle.** -/
theorem mohr (θ : ℝ) : (s.normal θ - s.centre) ^ 2 + s.shear θ ^ 2 = s.radiusSq := by
  have hn : s.normal θ - s.centre =
      (s.x - s.y) / 2 * (cos θ ^ 2 - sin θ ^ 2) + 2 * s.t * (sin θ * cos θ) := by
    unfold normal centre
    linear_combination ((s.x + s.y) / 2) * sin_sq_add_cos_sq θ
  rw [hn]
  unfold shear radiusSq
  linear_combination (((s.x - s.y) / 2) ^ 2 + s.t ^ 2) *
    (sin θ ^ 2 + cos θ ^ 2 + 1) * sin_sq_add_cos_sq θ

/-- **No plane has more normal stress than the first principal one.** -/
theorem normal_le (θ : ℝ) : s.normal θ ≤ s.principal := by
  have h : (s.normal θ - s.centre) ^ 2 ≤ s.radiusSq := by
    have := s.mohr θ
    nlinarith [sq_nonneg (s.shear θ)]
  have := (abs_le.mp (abs_le_sqrt h)).2
  unfold principal
  linarith

/-- The radius bounds the shear stress. -/
theorem abs_shear_le (θ : ℝ) : |s.shear θ| ≤ √s.radiusSq := by
  refine abs_le_sqrt ?_
  have := s.mohr θ
  nlinarith [sq_nonneg (s.normal θ - s.centre)]

/-- Von Mises, from the circle. -/
theorem misesSq_eq : s.misesSq = s.centre ^ 2 + 3 * s.radiusSq := by
  unfold misesSq centre radiusSq
  ring

/-- The same stresses seen in axes turned by `θ`. -/
noncomputable def turn (θ : ℝ) : PlaneStress := ⟨s.normal θ, s.x + s.y - s.normal θ, s.shear θ⟩

/-- **Von Mises does not depend on the axes.** -/
theorem misesSq_turn (θ : ℝ) : (s.turn θ).misesSq = s.misesSq := by
  rw [misesSq_eq, misesSq_eq, ← s.mohr θ]
  unfold turn centre radiusSq
  ring

/-- A von Mises check also bounds every normal stress: `3 σ² ≤ 4 σ_vM²`. -/
theorem sq_normal_le (θ : ℝ) : 3 * s.normal θ ^ 2 ≤ 4 * s.misesSq := by
  have m := s.mohr θ
  rw [misesSq_eq]
  nlinarith [sq_nonneg (s.shear θ), sq_nonneg (s.centre - 3 * (s.normal θ - s.centre))]

end PlaneStress

end Strength

end Englib
