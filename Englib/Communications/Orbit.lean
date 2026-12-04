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
# Orbits of communication satellites

A satellite on a circular orbit of radius `r` and period `T`. Gravity `μ / r²` must supply the
centripetal acceleration `v² / r` with `v = 2π r / T`.

## Main definitions

* `Orbit.speed`: `2π r / T`.
* `Orbit.radiusCube`: `μ T² / (4π²)`.

## Main statements

* `Orbit.circular_iff`: **gravity holds the satellite exactly when `r³ = μ T² / (4π²)`** (Kepler's
  third law); with the sidereal day this gives the geostationary radius.
* `Orbit.delay_le`: the signal delay up and down is at least `2 h / c`.

## Tags

orbit, Kepler, geostationary, satellite communications
-/

namespace Englib

namespace Orbit

/-- Speed on the orbit (m/s): radius `r` (m), period `T` (s). -/
noncomputable def speed (r T : ℝ) : ℝ := 2 * Real.pi * r / T

/-- Cube of the radius for a period `T` and a gravitational parameter `μ` (m³/s²). -/
noncomputable def radiusCube (μ T : ℝ) : ℝ := μ * T ^ 2 / (4 * Real.pi ^ 2)

/-- **Gravity holds the satellite on the circle exactly when `r³ = μ T² / (4π²)`.** -/
theorem circular_iff {μ r T : ℝ} (hr : r ≠ 0) (hT : T ≠ 0) :
    μ / r ^ 2 = speed r T ^ 2 / r ↔ r ^ 3 = radiusCube μ T := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold speed radiusCube
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    field_simp at h ⊢
    linarith

/-- The delay up and down is at least `2 h / c` when both paths are at least the altitude `h`. -/
theorem delay_le {h d₁ d₂ c : ℝ} (hc : 0 < c) (h₁ : h ≤ d₁) (h₂ : h ≤ d₂) :
    2 * h / c ≤ (d₁ + d₂) / c :=
  div_le_div_of_nonneg_right (by linarith) hc.le

end Orbit

end Englib
