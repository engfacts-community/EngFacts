/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Medical imaging

## Main definitions

* `Imaging.through`: share of a beam that crosses layers.
* `Imaging.echo`, `Imaging.pass`: ultrasound at the border of two materials.

## Main statements

* `Imaging.through_append`: layers multiply.
* `Imaging.two_rays`: **two measurements separate two materials**.
* `Imaging.echo_add_pass`: energy is kept; `match_layer`: **best layer between two materials**.
* `Imaging.effective`: tracer that decays and leaves the body.

## Implementation notes

Narrow beam of one energy; waves straight at a flat border; a thin matching layer is not modelled in
full. Models only, **not medical advice**.

## Tags

imaging, attenuation, ultrasound, tracer
-/

namespace Englib

namespace Imaging

/-- Share of a beam that crosses layers `(attenuation, thickness)`. -/
noncomputable def through (l : List (ℝ × ℝ)) : ℝ :=
  Real.exp (-(l.map fun p => p.1 * p.2).sum)

/-- **Layers multiply.** -/
theorem through_append (l k : List (ℝ × ℝ)) : through (l ++ k) = through l * through k := by
  rw [through, through, through, ← Real.exp_add, List.map_append, List.sum_append, neg_add]

/-- The logarithm gives the sum along the beam: what a scanner reconstructs. -/
theorem log_through (l : List (ℝ × ℝ)) :
    -Real.log (through l) = (l.map fun p => p.1 * p.2).sum := by
  rw [through, Real.log_exp, neg_neg]

/-- **Two measurements separate two materials** of unknown amounts `x`, `y`, at two energies with
attenuations `a b` and `c d`. -/
theorem two_rays {K : Type} [Field K] {a b c d x y m n : K} (hd : a * d - b * c ≠ 0)
    (h1 : a * x + b * y = m) (h2 : c * x + d * y = n) :
    x = (m * d - b * n) / (a * d - b * c) ∧ y = (a * n - m * c) / (a * d - b * c) := by
  rw [eq_div_iff hd, eq_div_iff hd]
  constructor
  · linear_combination d * h1 - b * h2
  · linear_combination a * h2 - c * h1

/-- Share of the energy sent back at the border of materials of impedance `y` and `z`. -/
def echo {K : Type} [Field K] (y z : K) : K := ((z - y) / (z + y)) ^ 2

/-- Share of the energy that passes. -/
def pass {K : Type} [Field K] (y z : K) : K := 4 * y * z / (y + z) ^ 2

/-- **Energy is kept.** -/
theorem echo_add_pass {K : Type} [Field K] {y z : K} (h : y + z ≠ 0) :
    echo y z + pass y z = 1 := by
  rw [echo, pass, div_pow, add_comm z y, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
  ring

/-- **Best layer**: between impedances `y` and `z`, the one with `m² = y z` lets the most energy
through both borders (echoes between the borders not counted). -/
theorem match_layer {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {y z m x : K}
    (hy : 0 < y) (hz : 0 < z) (hm : 0 < m) (hx : 0 < x) (he : m ^ 2 = y * z) :
    pass y x * pass x z ≤ pass y m * pass m z := by
  have key (t : K) : pass y t * pass t z = 16 * y * z * (t / ((y + t) * (t + z))) ^ 2 := by
    rw [pass, pass, div_mul_div_comm, div_pow, mul_div_assoc', mul_pow]
    congr 1
    ring
  rw [key, key]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : m * ((y + x) * (x + z)) - x * ((y + m) * (m + z)) = m * (x - m) ^ 2 := by
    linear_combination (x - m) * he
  nlinarith [mul_nonneg hm.le (sq_nonneg (x - m))]

/-- **Tracer that decays** (rate `a`) **and leaves the body** (rate `b`): the rates add. -/
theorem effective (a b t : ℝ) :
    Real.exp (-(a * t)) * Real.exp (-(b * t)) = Real.exp (-((a + b) * t)) := by
  rw [← Real.exp_add]
  congr 1
  ring

end Imaging

end Englib
