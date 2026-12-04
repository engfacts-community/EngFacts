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
# Sizing a flywheel

A flywheel smooths the speed of a machine. Between its fastest `ω₁` and slowest `ω₂` speeds it gives
back the energy `I (ω₁² - ω₂²) / 2`.

## Main definitions

* `Flywheel.energy`: `I ω² / 2`.
* `Flywheel.inertia`: inertia for an energy swing `ΔE`, a mean speed `ωm` and a coefficient of
  fluctuation `Cs`.

## Main statements

* `Flywheel.swing`: **the energy swing is `I ωm² Cs`** with `ωm = (ω₁ + ω₂) / 2` and
  `Cs = (ω₁ - ω₂) / ωm`.
* `Flywheel.inertia_swing`: the inertia found absorbs exactly the swing asked.

## Tags

flywheel, coefficient of fluctuation, kinetic energy
-/

namespace Englib

namespace Flywheel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Kinetic energy (J): inertia `I` (kg m²), speed `ω` (rad/s). -/
def energy (I ω : K) : K := I * ω ^ 2 / 2

/-- Inertia (kg m²) for a swing `ΔE` (J), mean speed `ωm`, coefficient `Cs`. -/
def inertia (ΔE ωm Cs : K) : K := ΔE / (ωm ^ 2 * Cs)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The energy swing is `I ωm² Cs`.** -/
theorem swing (I ω₁ ω₂ : K) :
    energy I ω₁ - energy I ω₂ =
      I * ((ω₁ + ω₂) / 2) ^ 2 * ((ω₁ - ω₂) / ((ω₁ + ω₂) / 2)) := by
  unfold energy
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The inertia found absorbs the swing asked. -/
theorem inertia_swing {ΔE ωm Cs : K} (hω : ωm ≠ 0) (hC : Cs ≠ 0) :
    inertia ΔE ωm Cs * ωm ^ 2 * Cs = ΔE := by
  unfold inertia
  field_simp

end Flywheel

end Englib
