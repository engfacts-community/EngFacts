/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Validity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Thin cylindrical pressure vessel

## Main definitions

* `Pressure.Vessel`; `hoop`, `axial`: membrane stresses.
* `Pressure.Vessel.Thin`: range of the theory; the ratio is a parameter.
* `Pressure.Vessel.Check`.

## Main statements

* `Pressure.Vessel.hoop_balance`, `axial_balance`: balance of forces.
* `Pressure.Vessel.axial_le_hoop`: the hoop stress governs.
* `Pressure.Vessel.not_check_of_not_thin`: **thick vessels are refused**.

## Implementation notes

Internal pressure only, away from ends, openings and welds. Design codes ask
much more (fatigue, fracture, creep, local stress).

## Tags

pressure vessel, pipe, hoop stress, membrane, range of validity
-/

namespace EngFacts

namespace Pressure

/-- A cylinder under internal pressure. -/
structure Vessel where
  /-- Pressure. -/
  p : ℚ
  /-- Mean radius. -/
  r : ℚ
  /-- Thickness. -/
  t : ℚ

namespace Vessel

variable (v : Vessel)

/-- Hoop stress. -/
def hoop : ℚ := v.p * v.r / v.t

/-- Axial stress of a closed cylinder. -/
def axial : ℚ := v.p * v.r / (2 * v.t)

/-- Two walls hold the pressure on a half cylinder of length `L`. -/
theorem hoop_balance (ht : v.t ≠ 0) (L : ℚ) :
    2 * (v.hoop * (v.t * L)) = v.p * (2 * v.r * L) := by
  unfold hoop
  field_simp

/-- The ring wall holds the pressure on the end. Both sides are divided by `π`. -/
theorem axial_balance (ht : v.t ≠ 0) : v.axial * (2 * v.r * v.t) = v.p * v.r ^ 2 := by
  unfold axial
  field_simp

/-- The hoop stress governs. -/
theorem axial_le_hoop (hp : 0 ≤ v.p) (hr : 0 ≤ v.r) (ht : 0 < v.t) : v.axial ≤ v.hoop := by
  unfold axial hoop
  rw [div_le_div_iff₀ (by linarith) ht]
  nlinarith [mul_nonneg (mul_nonneg hp hr) ht.le]

/-- Range of the thin theory: radius at least `ratio` thicknesses. -/
def Thin (ratio : ℚ) : Prop := 0 < v.t ∧ ratio * v.t ≤ v.r

/-- Within the range, the hoop stress is at most `allow`. -/
def Check (ratio allow : ℚ) : Prop := v.Thin ratio ∧ 0 ≤ v.p ∧ 0 ≤ v.r ∧ v.p * v.r ≤ allow * v.t

instance (ratio allow : ℚ) : Decidable (v.Check ratio allow) := by
  unfold Check Thin; infer_instance

/-- Both stresses are within the allowable one. -/
theorem stresses_le {ratio allow : ℚ} (h : v.Check ratio allow) :
    v.hoop ≤ allow ∧ v.axial ≤ allow := by
  have h1 : v.hoop ≤ allow := by
    rw [hoop, div_le_iff₀ h.1.1]; exact h.2.2.2
  exact ⟨h1, (v.axial_le_hoop h.2.1 h.2.2.1 h.1.1).trans h1⟩

/-- **Outside the range the check is refused.** -/
theorem not_check_of_not_thin {ratio allow : ℚ} (h : ¬ v.Thin ratio) : ¬ v.Check ratio allow :=
  fun hc => h hc.1

end Vessel

end Pressure

end EngFacts
