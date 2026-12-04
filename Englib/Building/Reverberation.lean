/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Echo time of a room (Sabine)

Sound in a room of volume `V` dies away in `T = k V / A`, where `A` is the total absorption (m²) and
`k ≈ 0.161` s/m.

## Main definitions

* `Reverberation.sabine`: the constant `0.161` s/m.
* `Reverberation.time`: `k V / A`.
* `Reverberation.absorption`: total absorption `∑ αᵢ Sᵢ`.

## Main statements

* `Reverberation.time_double`: **twice the absorption, half the time**.
* `Reverberation.time_anti`: more absorption, shorter time.
* `Reverberation.absorption_mono`: a more absorbing surface never lowers the total.

## Implementation notes

Diffuse sound field; for very absorbing rooms the Eyring formula is better.

## Tags

reverberation, Sabine, room acoustics, architectural acoustics
-/

namespace Englib

namespace Reverberation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Sabine's constant (s/m), at room temperature. -/
def sabine : ℚ := 161 / 1000

/-- Reverberation time (s): constant `k`, volume `V` (m³), absorption `A` (m²). -/
def time (k V A : K) : K := k * V / A

/-- Total absorption (m²): coefficients `α i`, areas `S i` (m²). -/
def absorption {ι : Type} [Fintype ι] (α S : ι → K) : K := ∑ i, α i * S i

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Twice the absorption, half the time.** -/
theorem time_double (k V A : K) : time k V (2 * A) = time k V A / 2 := by
  unfold time
  rw [div_div, mul_comm A 2]

/-- More absorption, shorter time. -/
theorem time_anti {k V A A' : K} (hkV : 0 ≤ k * V) (hA : 0 < A) (h : A ≤ A') :
    time k V A' ≤ time k V A :=
  div_le_div_of_nonneg_left hkV hA h

/-- A more absorbing surface never lowers the total. -/
theorem absorption_mono {ι : Type} [Fintype ι] {α α' S : ι → K} (hS : ∀ i, 0 ≤ S i)
    (h : ∀ i, α i ≤ α' i) : absorption α S ≤ absorption α' S :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hS i)

end Reverberation

end Englib
