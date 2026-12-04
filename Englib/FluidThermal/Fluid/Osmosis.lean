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
# Osmotic pressure (van 't Hoff)

A dilute solution with `c` mol/m³ of particles (`i` per dissolved unit) pulls water through a
membrane with the pressure `π = i c R T`.

## Main definitions

* `Osmosis.pressure`: `i c R T`.
* `Osmosis.permeate`: water flow through a membrane `A (Δp - Δπ)`.

## Main statements

* `Osmosis.pressure_mono`: more concentrated, higher pressure.
* `Osmosis.permeate_pos_iff`: **water flows out of the salty side exactly when the applied
  pressure exceeds the osmotic one** (reverse osmosis).

## Implementation notes

Dilute solutions; seawater is close to the limit of the formula.

## Tags

osmotic pressure, van 't Hoff, reverse osmosis, bio-fluids
-/

namespace Englib

namespace Osmosis

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Osmotic pressure (Pa): van 't Hoff factor `i`, concentration `c` (mol/m³), gas constant `R`
(J/(mol K)), temperature `T` (K). -/
def pressure (i c R T : K) : K := i * c * R * T

/-- Water flow per area through a membrane of permeability `A`. -/
def permeate (A Δp Δπ : K) : K := A * (Δp - Δπ)

/-- More concentrated, higher pressure. -/
theorem pressure_mono {i c c' R T : K} (h0 : 0 ≤ i * R * T) (h : c ≤ c') :
    pressure i c R T ≤ pressure i c' R T := by
  unfold pressure
  nlinarith

/-- **Reverse osmosis needs more than the osmotic pressure.** -/
theorem permeate_pos_iff {A Δp Δπ : K} (hA : 0 < A) : 0 < permeate A Δp Δπ ↔ Δπ < Δp := by
  unfold permeate
  rw [mul_pos_iff_of_pos_left hA, sub_pos]

end Osmosis

end Englib
