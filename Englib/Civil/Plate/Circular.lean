/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Calculus
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clamped circular plates

## Main definitions

* `Plate.IsClamped`: round plate under a uniform load, clamped at its edge.

## Main statements

* `Plate.IsClamped.eq`: **shape of the plate**; `deflection_le`: largest in the middle.

## Implementation notes

Thin elastic plate, small deflections, load and shape symmetric around the centre. Shear deformation
is neglected.

## Tags

plate, deflection
-/

namespace Englib

namespace Plate

/-- Deflection `w`, slope `p`, curvature sum `m` and its slope `s` at the distance `r` from the
centre; pressure `q`, plate stiffness `D`, radius `R`. -/
structure IsClamped (D q R : ℝ) (w p m s : ℝ → ℝ) : Prop where
  /-- Slope. -/
  slope : ∀ r, HasDerivAt w (p r) r
  /-- Curvatures along and around the radius. -/
  curvature : ∀ r, HasDerivAt (fun r => r * p r) (r * m r) r
  /-- Change of the curvature. -/
  change : ∀ r, HasDerivAt m (s r) r
  /-- Vertical balance of a disc. -/
  balance : ∀ r, HasDerivAt (fun r => r * s r) (r * (q / D)) r
  /-- Symmetry: flat in the middle. -/
  flat : p 0 = 0
  /-- Symmetry: the curvature does not change in the middle. -/
  even : s 0 = 0
  /-- The edge does not move. -/
  edge : w R = 0
  /-- The edge does not turn. -/
  clamp : p R = 0

namespace IsClamped

variable {D q R : ℝ} {w p m s : ℝ → ℝ}

/-- **Shape of the plate.** -/
theorem eq (h : IsClamped D q R w p m s) (hR : R ≠ 0) (r : ℝ) :
    w r = q / (64 * D) * (R ^ 2 - r ^ 2) ^ 2 := by
  have hp2 (c x : ℝ) : HasDerivAt (fun r => c * r ^ 2) (c * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul c
  have hp4 (c x : ℝ) : HasDerivAt (fun r => c * r ^ 4) (c * (4 * x ^ 3)) x := by
    simpa using (hasDerivAt_pow 4 x).const_mul c
  have hs (r : ℝ) : s r = q / D / 2 * r := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [h.even]
    · have e := eq_of_hasDerivAt h.balance (g := fun r => q / D / 2 * r ^ 2)
        (fun x => by convert hp2 (q / D / 2) x using 1; ring) (by simp) r
      have : r * (s r - q / D / 2 * r) = 0 := by linear_combination e
      linarith [(mul_eq_zero.mp this).resolve_left hr]
  have hm (r : ℝ) : m r = m 0 + q / D / 4 * r ^ 2 :=
    eq_of_hasDerivAt h.change (g := fun r => m 0 + q / D / 4 * r ^ 2)
      (fun x => by rw [hs x]; convert (hp2 (q / D / 4) x).const_add (m 0) using 1; ring)
      (by simp) r
  have hp (r : ℝ) : p r = m 0 / 2 * r + q / D / 16 * r ^ 3 := by
    rcases eq_or_ne r 0 with rfl | hr
    · simp [h.flat]
    · have e := eq_of_hasDerivAt h.curvature (g := fun r => m 0 / 2 * r ^ 2 + q / D / 16 * r ^ 4)
        (fun x => by
          rw [hm x]
          convert (hp2 (m 0 / 2) x).fun_add (hp4 (q / D / 16) x) using 1
          ring) (by simp) r
      have : r * (p r - (m 0 / 2 * r + q / D / 16 * r ^ 3)) = 0 := by linear_combination e
      linarith [(mul_eq_zero.mp this).resolve_left hr]
  have hw (r : ℝ) : w r = w 0 + (m 0 / 4 * r ^ 2 + q / D / 64 * r ^ 4) :=
    eq_of_hasDerivAt h.slope (g := fun r => w 0 + (m 0 / 4 * r ^ 2 + q / D / 64 * r ^ 4))
      (fun x => by
        rw [hp x]
        convert ((hp2 (m 0 / 4) x).fun_add (hp4 (q / D / 64) x)).const_add (w 0) using 1
        ring) (by simp) r
  have m0 : m 0 = -(q / D / 8 * R ^ 2) := by
    have : R * (m 0 / 2 + q / D / 16 * R ^ 2) = 0 := by
      linear_combination (hp R).symm.trans h.clamp
    linarith [(mul_eq_zero.mp this).resolve_left hR]
  have w0 := (hw R).symm.trans h.edge
  rw [m0] at w0
  rw [hw r, m0, show q / (64 * D) = q / D / 64 by rw [div_div, mul_comm]]
  linear_combination w0

/-- **The deflection is largest in the middle.** -/
theorem deflection_le (h : IsClamped D q R w p m s) (hR : 0 < R) (hD : 0 < D) (hq : 0 ≤ q) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ R) : w r ≤ q * R ^ 4 / (64 * D) := by
  rw [h.eq hR.ne', show q * R ^ 4 / (64 * D) = q / (64 * D) * R ^ 4 by ring]
  have a : 0 ≤ R ^ 2 - r ^ 2 := by nlinarith
  have b : R ^ 2 - r ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg r]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

end IsClamped

end Plate

end Englib
