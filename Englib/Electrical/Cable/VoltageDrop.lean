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
# Voltage drop in a cable

A single-phase circuit of length `L` carries `I` out and back through conductors of section `A` and
resistivity `ρ`: the drop is `2 L I ρ / A`.

## Main definitions

* `VoltageDrop.drop`: the drop (V).
* `VoltageDrop.minSection`: smallest section for a limit `ΔU`.
* `VoltageDrop.dropThree`: three-phase drop `√3 L I ρ / A`, written with `r3 = √3` as a parameter.

## Main statements

* `VoltageDrop.drop_le_iff`: **within the limit exactly when `A ≥ minSection`**.
* `VoltageDrop.drop_double`: twice the length, twice the drop.

## Implementation notes

Resistance only (power factor 1, no reactance), conductor at its working temperature (use `ρ` at
that temperature). The limit (for example a few % of the voltage) comes from the rules of the
country.

## Tags

voltage drop, cable sizing, conductor
-/

namespace Englib

namespace VoltageDrop

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Drop (V): resistivity `ρ` (Ω mm²/m), length `L` (m), current `I` (A), section `A` (mm²). -/
def drop (ρ L I A : K) : K := 2 * L * I * ρ / A

/-- Three-phase drop between phases; `r3` stands for `√3`. -/
def dropThree (r3 ρ L I A : K) : K := r3 * L * I * ρ / A

/-- Smallest section (mm²) for a drop at most `ΔU` (V). -/
def minSection (ρ L I ΔU : K) : K := 2 * L * I * ρ / ΔU

/-- **Within the limit exactly when the section is at least `minSection`.** -/
theorem drop_le_iff {ρ L I A ΔU : K} (hA : 0 < A) (hU : 0 < ΔU) :
    drop ρ L I A ≤ ΔU ↔ minSection ρ L I ΔU ≤ A := by
  unfold drop minSection
  rw [div_le_iff₀ hA, div_le_iff₀ hU]
  constructor <;> intro h <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Twice the length, twice the drop. -/
theorem drop_double (ρ L I A : K) : drop ρ (2 * L) I A = 2 * drop ρ L I A := by
  unfold drop
  ring

end VoltageDrop

end Englib
