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
# Elastic solids

## Main definitions

* `Elastic.strain`: Hooke's law along one principal direction.
* `Elastic.energy`: stored energy per unit volume.

## Main statements

* `Elastic.volume`: change of volume.
* `Elastic.stress_eq`: stresses from strains.
* `Elastic.energy_nonneg`: energy is never negative for a Poisson ratio from -1 to 1/2;
  `energy_neg`: **above 1/2 it would be**.
* `Elastic.blocked`: stress of a heated bar that cannot expand.

## Implementation notes

Small strains, the same properties in every direction, principal directions.

## Tags

elasticity, Hooke, Poisson ratio, thermal stress
-/

namespace Englib

namespace Elastic

variable {K : Type} [Field K]

/-- Strain along the stress `s`, with the stresses `t` and `u` across. -/
def strain (E ν s t u : K) : K := (s - ν * (t + u)) / E

/-- Change of volume. -/
theorem volume (E ν s t u : K) :
    strain E ν s t u + strain E ν t u s + strain E ν u s t = (1 - 2 * ν) * (s + t + u) / E := by
  unfold strain
  ring

/-- **Stress from strains.** -/
theorem stress_eq {E ν s t u : K} (hE : E ≠ 0) (h1 : 1 + ν ≠ 0) (h2 : 1 - 2 * ν ≠ 0) :
    s = E / (1 + ν) * (strain E ν s t u + ν / (1 - 2 * ν) *
      (strain E ν s t u + strain E ν t u s + strain E ν u s t)) := by
  rw [volume, mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ h2]
  unfold strain
  field_simp
  ring

/-- Stored energy per unit volume. -/
def energy (E ν s t u : K) : K :=
  (s * strain E ν s t u + t * strain E ν t u s + u * strain E ν u s t) / 2

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem energy_eq (E ν s t u : K) : energy E ν s t u =
    ((1 + ν) * ((s - t) ^ 2 + (t - u) ^ 2 + (u - s) ^ 2) + (1 - 2 * ν) * (s + t + u) ^ 2) /
      (6 * E) := by
  unfold energy strain
  rw [show (6 : K) * E = 6 * E from rfl]
  by_cases hE : E = 0
  · simp [hE]
  · field_simp
    ring

/-- **Energy is never negative** in the usual range. -/
theorem energy_nonneg {E ν : K} (hE : 0 < E) (h1 : -1 ≤ ν) (h2 : ν ≤ 1 / 2) (s t u : K) :
    0 ≤ energy E ν s t u := by
  rw [energy_eq]
  have a : 0 ≤ 1 + ν := by linarith
  have b : 0 ≤ 1 - 2 * ν := by linarith
  positivity

/-- **A Poisson ratio above 1/2 is impossible**: pressure would store negative energy. -/
theorem energy_neg {E ν p : K} (hE : 0 < E) (h : 1 / 2 < ν) (hp : p ≠ 0) :
    energy E ν p p p < 0 := by
  rw [energy_eq]
  refine div_neg_of_neg_of_pos ?_ (by linarith)
  have a : 1 - 2 * ν < 0 := by linarith
  have b : 0 < (p + p + p) ^ 2 := by
    have : p + p + p ≠ 0 := by
      intro e
      exact hp (by linarith)
    positivity
  have := mul_neg_of_neg_of_pos a b
  linarith [show (1 + ν) * ((p - p) ^ 2 + (p - p) ^ 2 + (p - p) ^ 2) = 0 by ring]

/-- **Heated bar that cannot expand**: elastic strain plus thermal strain is zero. -/
theorem blocked {E α dT s : K} (hE : E ≠ 0) (h : strain E 0 s 0 0 + α * dT = 0) :
    s = -(E * α * dT) := by
  unfold strain at h
  field_simp at h
  linarith

end Elastic

end Englib
