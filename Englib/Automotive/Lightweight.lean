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
# Choosing a light material

A tie (a bar in tension) of length `L` must have the axial stiffness `k`. Its area must be
`k L / E`, so its mass is `ρ k L² / E`.

## Main definitions

* `Lightweight.tieMass`: `ρ k L² / E`.

## Main statements

* `Lightweight.tieMass_le_iff`: **the lighter tie is the one with the smaller `ρ / E`**.
* `Lightweight.tieMass_stiffness`: the tie has exactly the stiffness asked.

## Implementation notes

Ties only. For panels and beams in bending the index is different (`ρ / E^(1/3)`, `ρ / E^(1/2)`).

## Tags

material selection, specific stiffness, lightweight design, Ashby
-/

namespace Englib

namespace Lightweight

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Mass (kg) of a tie of stiffness `k` (N/m) and length `L` (m), made of a material of density `ρ`
(kg/m³) and modulus `E` (Pa). -/
def tieMass (ρ E k L : K) : K := ρ * k * L ^ 2 / E

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The tie has exactly the stiffness asked: area `k L / E` gives `E A / L = k`. -/
theorem tieMass_stiffness {E k L : K} (hE : E ≠ 0) (hL : L ≠ 0) : E * (k * L / E) / L = k := by
  field_simp

/-- **For the same stiffness, the lighter tie is the one with the smaller `ρ / E`.** -/
theorem tieMass_le_iff {ρ E ρ' E' k L : K} (hk : 0 < k * L ^ 2) :
    tieMass ρ E k L ≤ tieMass ρ' E' k L ↔ ρ / E ≤ ρ' / E' := by
  unfold tieMass
  rw [show ρ * k * L ^ 2 / E = ρ / E * (k * L ^ 2) by ring,
    show ρ' * k * L ^ 2 / E' = ρ' / E' * (k * L ^ 2) by ring]
  exact mul_le_mul_iff_left₀ hk

end Lightweight

end Englib
