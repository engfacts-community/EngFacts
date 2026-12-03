/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insulation and heat loss of buildings

## Main definitions

* `Building.Wall`: part of the envelope made of layers; `Building.Wall.resistance`.
* `Building.House`, `Building.House.Check`: is the heating strong enough, are surfaces warm enough?

## Main statements

* `Building.insulate`: more insulation, less loss; `Building.insulate_gain`: **each added centimetre
  saves less than the one before**.
* `Building.inside_surface`: temperature of the inside surface.
* `Building.surface_mono`: a better wall has a warmer surface (less damp).
* `Building.House.loss_le`: what the check proves.

## Implementation notes

Steady heat, one direction. Corners and joints (thermal bridges) and air changes are one given
coefficient. Sun, people and the heat stored in walls are not counted. Data are evidence.

## Tags

building, insulation, thermal resistance, heat loss, condensation
-/

namespace Englib

namespace Building

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Heat through a wall: area, temperature difference, resistance. -/
def loss (A dT R : K) : K := A * dT / R

/-- **More insulation, less loss.** -/
theorem insulate {A dT R S : K} (hA : 0 ≤ A * dT) (hR : 0 < R) (h : R ≤ S) :
    loss A dT S ≤ loss A dT R := div_le_div_of_nonneg_left hA hR h

/-- **Each added layer saves at most as much as the one before**, for equal layers `r`. -/
theorem insulate_gain {A dT R r : K} (hA : 0 ≤ A * dT) (hR : 0 < R) (hr : 0 ≤ r) :
    loss A dT (R + r) - loss A dT (R + r + r) ≤ loss A dT R - loss A dT (R + r) := by
  have h1 : 0 < R + r := by linarith
  have h2 : 0 < R + r + r := by linarith
  have e : loss A dT R - loss A dT (R + r) - (loss A dT (R + r) - loss A dT (R + r + r)) =
      A * dT * (2 * r ^ 2) / (R * (R + r) * (R + r + r)) := by
    unfold loss
    field_simp
    ring
  have : 0 ≤ A * dT * (2 * r ^ 2) / (R * (R + r) * (R + r + r)) := by positivity
  linarith

/-- Temperature of the inside surface: room `Ti`, outside `To`, resistance `R` of the whole wall,
of which `ri` is the air at the inside surface. -/
def surface (Ti To R ri : K) : K := Ti - ri / R * (Ti - To)

/-- The heat that crosses the inside air is the heat that crosses the wall. -/
theorem inside_surface {Ti To R ri : K} (hr : ri ≠ 0) :
    (Ti - surface Ti To R ri) / ri = (Ti - To) / R := by
  unfold surface
  field_simp
  ring

/-- **A better wall has a warmer surface.** -/
theorem surface_mono {Ti To R S ri : K} (hT : To ≤ Ti) (hri : 0 ≤ ri) (hR : 0 < R) (h : R ≤ S) :
    surface Ti To R ri ≤ surface Ti To S ri := by
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hri hR h) (sub_nonneg.mpr hT)
  unfold surface
  linarith

end Field

/-- A wall, roof, floor or window. -/
structure Wall where
  /-- Area. -/
  area : ℚ
  /-- Resistance of the air at the inside surface. -/
  inside : ℚ
  /-- Resistance of the air at the outside surface. -/
  outside : ℚ
  /-- Layers: thickness and upper bound of the conductivity. -/
  layers : List (ℚ × ℚ)

namespace Wall

variable (w : Wall)

/-- Resistance of the whole wall. -/
def resistance : ℚ := w.inside + (w.layers.map fun l => l.1 / l.2).sum + w.outside

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 ≤ w.area ∧ 0 < w.inside ∧ 0 ≤ w.outside ∧ ∀ l ∈ w.layers, 0 ≤ l.1 ∧ 0 < l.2

instance decidableSound : Decidable w.Sound := by unfold Sound; infer_instance

theorem resistance_pos (h : w.Sound) : 0 < w.resistance := by
  have := List.sum_nonneg (l := w.layers.map fun l => l.1 / l.2) (by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (h.2.2.2 l hl).1 (h.2.2.2 l hl).2.le)
  unfold resistance
  linarith [h.2.1, h.2.2.1]

end Wall

/-- A heated building. -/
structure House where
  /-- Room temperature. -/
  room : ℚ
  /-- Coldest outside temperature. -/
  cold : ℚ
  /-- Walls, roof, floor, windows. -/
  walls : List Wall
  /-- Loss per degree through joints and by air changes. -/
  extra : ℚ
  /-- Power of the heating. -/
  heating : ℚ
  /-- Lowest allowed temperature of an inside surface. -/
  dew : ℚ

namespace House

variable (h : House)

/-- Loss at the outside temperature `t`. -/
def total (t : ℚ) : ℚ :=
  (h.walls.map fun w => loss w.area (h.room - t) w.resistance).sum + h.extra * (h.room - t)

/-- **Exact check**: heating and surfaces. -/
def Check : Prop :=
  h.cold ≤ h.room ∧ 0 ≤ h.extra ∧ (∀ w ∈ h.walls, w.Sound) ∧ h.total h.cold ≤ h.heating ∧
    ∀ w ∈ h.walls, h.dew ≤ surface h.room h.cold w.resistance w.inside

instance decidableCheck : Decidable h.Check := by unfold Check; infer_instance

variable {h}

/-- **The heating is enough**, whenever it is no colder outside than `cold`. -/
theorem loss_le (hc : h.Check) {t : ℚ} (ht : h.cold ≤ t) : h.total t ≤ h.heating := by
  obtain ⟨-, he, hw, hl, -⟩ := hc
  refine le_trans (add_le_add (List.sum_le_sum fun w hm => ?_) ?_) hl
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (hw w hm).1)
      (w.resistance_pos (hw w hm)).le
  · exact mul_le_mul_of_nonneg_left (by linarith) he

/-- **Every inside surface is warm enough.** -/
theorem dew_le (hc : h.Check) {t : ℚ} (ht : h.cold ≤ t) {w : Wall} (hm : w ∈ h.walls) :
    h.dew ≤ surface h.room t w.resistance w.inside := by
  obtain ⟨-, -, hw, -, hd⟩ := hc
  refine (hd w hm).trans ?_
  have hp := w.resistance_pos (hw w hm)
  have := mul_le_mul_of_nonneg_left (by linarith : h.room - t ≤ h.room - h.cold)
    (div_nonneg (hw w hm).2.1.le hp.le)
  unfold surface
  linarith

end House

end Building

end Englib
