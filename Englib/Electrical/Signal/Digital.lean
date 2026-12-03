/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Round
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digital signals

## Main definitions

* `Digital.quantise`: rounding to steps.
* `Digital.Code`: words that differ in at least `d` places.

## Main statements

* `Digital.abs_sub_quantise_le`: rounding error at most half a step.
* `Digital.Code.detects`: errors in fewer than `d` places are noticed.
* `Digital.Code.corrects`: **errors in at most `e` places are corrected if `2 e < d`**.

## Implementation notes

No clipping: the signal stays within the range of the converter. Errors
change symbols, never lose them.

## Tags

quantisation, error correction, Hamming distance
-/

namespace Englib

namespace Digital

section Quantise

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Round to a multiple of the step `s`. -/
def quantise (s x : K) : K := s * round (x / s)

/-- **Rounding error at most half a step.** -/
theorem abs_sub_quantise_le {s : K} (hs : 0 < s) (x : K) : |x - quantise s x| ≤ s / 2 := by
  have e : x - quantise s x = s * (x / s - round (x / s)) := by
    unfold quantise
    rw [mul_sub, mul_div_cancel₀ _ hs.ne']
  rw [e, abs_mul, abs_of_pos hs]
  have := mul_le_mul_of_nonneg_left (abs_sub_round (x / s)) hs.le
  linarith

end Quantise

variable {n : ℕ} {A : Type} [DecidableEq A]

/-- Any two different words differ in at least `d` places. -/
def Code (C : Set (Fin n → A)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

namespace Code

variable {C : Set (Fin n → A)} {d : ℕ}

/-- **Errors are noticed**: a changed word is not another word of the code. -/
theorem detects (h : Code C d) {u r : Fin n → A} (hu : u ∈ C) (hne : u ≠ r)
    (hr : hammingDist u r < d) : r ∉ C := fun hC => absurd (h u hu r hC hne) (not_le.mpr hr)

/-- **Errors are corrected**: only one word of the code is near enough. -/
theorem corrects (h : Code C d) {u v r : Fin n → A} {e : ℕ} (he : 2 * e < d) (hu : u ∈ C)
    (hv : v ∈ C) (h1 : hammingDist u r ≤ e) (h2 : hammingDist v r ≤ e) : u = v := by
  by_contra hne
  have a := h u hu v hv hne
  have b := hammingDist_triangle u r v
  rw [hammingDist_comm r v] at b
  omega

end Code

end Digital

end Englib
