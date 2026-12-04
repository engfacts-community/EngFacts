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
# Oxygen inside a tissue scaffold

Oxygen enters a slab of thickness `L` from one face at the level `C₀`, diffuses (`D`) and is used
by the cells at a constant rate `Q`. The level at a depth `x` is `C₀ - Q x (2L - x) / (2D)`; it is
lowest at the far face.

## Main definitions

* `ScaffoldOxygen.level`: oxygen level at the depth `x`.

## Main statements

* `ScaffoldOxygen.lowest`: the far face has the lowest level.
* `ScaffoldOxygen.all_nonneg_iff`: **every cell gets oxygen exactly when `L² ≤ 2 D C₀ / Q`**.

## Implementation notes

Steady state, zero-order consumption, no flow through the slab, far face sealed. The formula solves
`D C'' = Q` with `C(0) = C₀`, `C'(L) = 0`.

## Tags

tissue engineering, scaffold, oxygen diffusion
-/

namespace Englib

namespace ScaffoldOxygen

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Oxygen level at the depth `x`: surface level `C₀`, consumption `Q`, diffusivity `D`,
thickness `L`. -/
def level (C₀ Q D L x : K) : K := C₀ - Q * x * (2 * L - x) / (2 * D)

/-- The far face has the lowest level. -/
theorem lowest {C₀ Q D L x : K} (hQ : 0 ≤ Q) (hD : 0 < D) :
    level C₀ Q D L L ≤ level C₀ Q D L x := by
  unfold level
  have : Q * x * (2 * L - x) ≤ Q * L * (2 * L - L) := by nlinarith [mul_nonneg hQ (sq_nonneg (L -
  x))]
  have := div_le_div_of_nonneg_right this (by positivity : (0 : K) ≤ 2 * D)
  linarith

/-- **Every cell gets oxygen exactly when `L² ≤ 2 D C₀ / Q`.** -/
theorem all_nonneg_iff {C₀ Q D L : K} (hQ : 0 < Q) (hD : 0 < D) :
    (∀ x, 0 ≤ level C₀ Q D L x) ↔ L ^ 2 ≤ 2 * D * C₀ / Q := by
  constructor
  · intro h
    have := h L
    unfold level at this
    rw [le_div_iff₀ hQ]
    rw [sub_nonneg, div_le_iff₀ (by positivity)] at this
    nlinarith
  · intro h x
    have := lowest (C₀ := C₀) (x := x) (L := L) hQ.le hD
    have h0 : 0 ≤ level C₀ Q D L L := by
      unfold level
      rw [le_div_iff₀ hQ] at h
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end ScaffoldOxygen

end Englib
