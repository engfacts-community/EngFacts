/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Activated sludge

The biomass `X` in an aeration tank of volume `V` eats the pollution `S₀` of a flow `Q`. Some sludge
is taken out each day (flow `Qw`, concentration `Xw`).

## Main definitions

* `Sludge.sludgeAge`: `V X / (Qw Xw)` (days).
* `Sludge.foodToMass`: `Q S₀ / (V X)` (per day).
* `Sludge.wasteFlow`: waste flow for a chosen sludge age.

## Main statements

* `Sludge.sludgeAge_wasteFlow`: **that waste flow gives the chosen sludge age**.
* `Sludge.foodToMass_volume`: twice the tank, half the load.

## Implementation notes

Sludge leaving with the treated water is neglected; design values (age, load) are the engineer's.

## Tags

activated sludge, sludge age, SRT, F/M, wastewater
-/

namespace Englib

namespace Sludge

variable {K : Type} [Field K]

/-- Sludge age (days): tank `V` (m³), biomass `X` (kg/m³), waste flow `Qw` (m³/day) at `Xw`
(kg/m³). -/
def sludgeAge (V X Qw Xw : K) : K := V * X / (Qw * Xw)

/-- Food-to-microorganism ratio (1/day): flow `Q` (m³/day), pollution `S₀` (kg/m³). -/
def foodToMass (Q S₀ V X : K) : K := Q * S₀ / (V * X)

/-- Waste flow (m³/day) for a sludge age `θ`. -/
def wasteFlow (V X θ Xw : K) : K := V * X / (θ * Xw)

/-- **That waste flow gives the chosen sludge age.** -/
theorem sludgeAge_wasteFlow {V X θ Xw : K} (hV : V ≠ 0) (hX : X ≠ 0) (hθ : θ ≠ 0) (hw : Xw ≠ 0) :
    sludgeAge V X (wasteFlow V X θ Xw) Xw = θ := by
  unfold sludgeAge wasteFlow
  field_simp

/-- Twice the tank, half the load. -/
theorem foodToMass_volume (Q S₀ V X : K) : foodToMass Q S₀ (2 * V) X = foodToMass Q S₀ V X / 2 := by
  unfold foodToMass
  ring

end Sludge

end Englib
