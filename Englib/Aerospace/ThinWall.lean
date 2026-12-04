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
# Twisting a thin-walled tube (Bredt)

A closed thin-walled section (a wing box, a fuselage) under a torque `T`: the shear flow is
`q = T / (2 A)`, with `A` the area enclosed by the wall, and the stress `q / t`.

## Main definitions

* `ThinWall.shearFlow`, `ThinWall.shearStress`.

## Main statements

* `ThinWall.stress_le_iff`: **the stress is within `τa` exactly when `T ≤ 2 A t τa`**.
* `ThinWall.shearStress_double`: twice the thickness, half the stress.

## Implementation notes

Constant wall thickness, one closed cell, no buckling of the skin.

## Tags

Bredt–Batho, torsion, thin-walled, aerospace structures
-/

namespace Englib

namespace ThinWall

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Shear flow (N/m): torque `T` (N m), enclosed area `A` (m²). -/
def shearFlow (T A : K) : K := T / (2 * A)

/-- Shear stress (Pa) for a wall thickness `t` (m). -/
def shearStress (T A t : K) : K := shearFlow T A / t

/-- **The stress is within `τa` exactly when `T ≤ 2 A t τa`.** -/
theorem stress_le_iff {T A t τa : K} (hA : 0 < A) (ht : 0 < t) :
    shearStress T A t ≤ τa ↔ T ≤ 2 * A * t * τa := by
  unfold shearStress shearFlow
  rw [div_div, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Twice the thickness, half the stress. -/
theorem shearStress_double (T A t : K) : shearStress T A (2 * t) = shearStress T A t / 2 := by
  unfold shearStress
  rw [div_div, mul_comm t 2]

end ThinWall

end Englib
