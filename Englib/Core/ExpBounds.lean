/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Exact bounds for the exponential and the logarithm

Fractions `expLo q ≤ eˣ ≤ expHi q` (with `x = q`) that a checker can compute exactly, and a check
that a fraction lies below or above a logarithm. They let interval checks use `exp` and `log`:
decibels, radioactive decay, reaction rates, discounting.

## Main definitions

* `ExpBounds.expLo q`, `ExpBounds.expHi q`: fractions below and above `exp q`.
* `ExpBounds.expLoP q`, `ExpBounds.expHiP q`: the same, computed directly (used for `q ≥ 0`).
* `ExpBounds.roundDown x`, `ExpBounds.roundUp x`: `x` rounded down or up to 15 decimals.

## Main statements

* `ExpBounds.expLo_le`: **`expLo q ≤ exp q`**.
* `ExpBounds.le_expHi`: **`exp q ≤ expHi q`**.
* `ExpBounds.le_log`, `ExpBounds.log_le`: a fraction `c` with `expHi c ≤ a` lies below `log a`;
  one with `b ≤ expLo c` lies above `log b`.

## Implementation notes

The Taylor series with 20 terms and its remainder bound (`Real.exp_bound`, for `|r| ≤ 1`), then
`exp q = (exp (q / m))ᵐ`. Each bound is rounded outwards to 15 decimals so the fractions stay
small. For `q < 0` the bounds come from `exp q = 1 / exp (−q)`. The two bounds differ by about
`10⁻¹⁵` times the value for small `|q|`, and by more for large `|q|` (about `2 × 10⁻¹¹` at 50).
`Englib.Core.LogBounds` bounds `log` directly by a series, to about `5 × 10⁻¹⁰`; the check here
(`le_log`, `log_le`) is sharper but needs a guess of the logarithm to check.

## Tags

exponential, logarithm, Taylor series, interval arithmetic, verified bounds
-/

open Finset

namespace Englib

namespace ExpBounds

/-- Number of Taylor terms. -/
def terms : ℕ := 20

/-- Rounding grid: `10¹⁵`. -/
def grid : ℚ := 10 ^ 15

/-- `x` rounded down to the grid. -/
def roundDown (x : ℚ) : ℚ := ⌊x * grid⌋ / grid

/-- `x` rounded up to the grid. -/
def roundUp (x : ℚ) : ℚ := ⌈x * grid⌉ / grid

lemma grid_pos : (0 : ℚ) < grid := by norm_num [grid]

lemma roundDown_le (x : ℚ) : roundDown x ≤ x := by
  rw [roundDown, div_le_iff₀ grid_pos]
  exact Int.floor_le _

lemma le_roundUp (x : ℚ) : x ≤ roundUp x := by
  rw [roundUp, le_div_iff₀ grid_pos]
  exact Int.le_ceil _

/-- Taylor sum `∑_{i < n} rⁱ / i!`. -/
def taylor (r : ℚ) : ℚ := ∑ i ∈ range terms, r ^ i / i.factorial

/-- Remainder bound `|r|ⁿ (n + 1) / (n! n)`. -/
def remainder (r : ℚ) : ℚ := |r| ^ terms * ((terms.succ : ℚ) / (terms.factorial * terms))

/-- For `|r| ≤ 1`, `exp r` is within `remainder r` of `taylor r`. -/
lemma abs_exp_sub_taylor {r : ℚ} (hr : |r| ≤ 1) :
    |Real.exp r - (taylor r : ℝ)| ≤ (remainder r : ℝ) := by
  have h := Real.exp_bound (x := (r : ℝ)) (by exact_mod_cast hr) (n := terms) (by norm_num [terms])
  simpa [taylor, remainder] using h

/-- Number of pieces: `exp q = (exp (q / m))ᵐ` with `|q / m| ≤ 1`. -/
def pieces (q : ℚ) : ℕ := ⌈|q|⌉.toNat + 1

lemma pieces_pos (q : ℚ) : 0 < pieces q := Nat.succ_pos _

lemma abs_div_pieces_le (q : ℚ) : |q / pieces q| ≤ 1 := by
  have hp : (0 : ℚ) < pieces q := by exact_mod_cast pieces_pos q
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  have h1 : |q| ≤ (⌈|q|⌉ : ℚ) := Int.le_ceil _
  have h2 : (⌈|q|⌉ : ℚ) ≤ (⌈|q|⌉.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat _
  simp only [pieces, Nat.cast_add, Nat.cast_one]
  linarith

/-- A fraction below `exp q` (direct; precise for `q ≥ 0`). -/
def expLoP (q : ℚ) : ℚ :=
  let r := q / pieces q
  roundDown (roundDown (max 0 (taylor r - remainder r)) ^ pieces q)

/-- A fraction above `exp q` (direct; precise for `q ≥ 0`). -/
def expHiP (q : ℚ) : ℚ :=
  let r := q / pieces q
  roundUp (roundUp (taylor r + remainder r) ^ pieces q)

lemma exp_eq_pow (q : ℚ) : Real.exp q = Real.exp ((q / pieces q : ℚ) : ℝ) ^ pieces q := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hp : (pieces q : ℝ) ≠ 0 := by exact_mod_cast (pieces_pos q).ne'
  push_cast
  field_simp

/-- `expLoP q ≤ exp q`. -/
theorem expLoP_le (q : ℚ) : (expLoP q : ℝ) ≤ Real.exp q := by
  set r : ℚ := q / pieces q with hr
  have hb := abs_exp_sub_taylor (abs_div_pieces_le q)
  rw [← hr] at hb
  have hlo : ((roundDown (max 0 (taylor r - remainder r)) : ℚ) : ℝ) ≤ Real.exp r := by
    have e1 : ((roundDown (max 0 (taylor r - remainder r)) : ℚ) : ℝ) ≤
        ((max 0 (taylor r - remainder r) : ℚ) : ℝ) := by exact_mod_cast roundDown_le _
    refine e1.trans ?_
    push_cast
    refine max_le (Real.exp_pos _).le ?_
    have := (abs_le.1 hb).1
    linarith
  have h0 : (0 : ℝ) ≤ ((roundDown (max 0 (taylor r - remainder r)) : ℚ) : ℝ) := by
    have hm : (0 : ℚ) ≤ max 0 (taylor r - remainder r) * grid :=
      mul_nonneg (le_max_left _ _) grid_pos.le
    have hf : (0 : ℚ) ≤ (⌊max 0 (taylor r - remainder r) * grid⌋ : ℚ) := by
      exact_mod_cast Int.floor_nonneg.2 hm
    have : (0 : ℚ) ≤ roundDown (max 0 (taylor r - remainder r)) :=
      div_nonneg hf grid_pos.le
    exact_mod_cast this
  calc (expLoP q : ℝ) ≤ ((roundDown (max 0 (taylor r - remainder r)) ^ pieces q : ℚ) : ℝ) := by
        exact_mod_cast roundDown_le _
    _ = ((roundDown (max 0 (taylor r - remainder r)) : ℚ) : ℝ) ^ pieces q := by push_cast; rfl
    _ ≤ Real.exp r ^ pieces q := pow_le_pow_left₀ h0 hlo _
    _ = Real.exp q := (exp_eq_pow q).symm

/-- `exp q ≤ expHiP q`. -/
theorem le_expHiP (q : ℚ) : Real.exp q ≤ (expHiP q : ℝ) := by
  set r : ℚ := q / pieces q with hr
  have hb := abs_exp_sub_taylor (abs_div_pieces_le q)
  rw [← hr] at hb
  have hhi : Real.exp r ≤ ((roundUp (taylor r + remainder r) : ℚ) : ℝ) := by
    have e1 : ((taylor r + remainder r : ℚ) : ℝ) ≤
        ((roundUp (taylor r + remainder r) : ℚ) : ℝ) := by
      exact_mod_cast le_roundUp _
    refine le_trans ?_ e1
    push_cast
    have := (abs_le.1 hb).2
    linarith
  calc Real.exp q = Real.exp r ^ pieces q := exp_eq_pow q
    _ ≤ ((roundUp (taylor r + remainder r) : ℚ) : ℝ) ^ pieces q :=
        pow_le_pow_left₀ (Real.exp_pos _).le hhi _
    _ = ((roundUp (taylor r + remainder r) ^ pieces q : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (expHiP q : ℝ) := by exact_mod_cast le_roundUp _

/-- A fraction below `exp q`. For `q < 0` it is `1 / expHiP (−q)`, so its error is relative. -/
def expLo (q : ℚ) : ℚ := if q < 0 ∧ 0 < expHiP (-q) then 1 / expHiP (-q) else expLoP q

/-- A fraction above `exp q`. For `q < 0` it is `1 / expLoP (−q)`, so its error is relative. -/
def expHi (q : ℚ) : ℚ := if q < 0 ∧ 0 < expLoP (-q) then 1 / expLoP (-q) else expHiP q

lemma exp_eq_inv (q : ℚ) : Real.exp q = 1 / Real.exp ((-q : ℚ) : ℝ) := by
  rw [Rat.cast_neg, Real.exp_neg, one_div, inv_inv]

/-- **`expLo q ≤ exp q`.** -/
theorem expLo_le (q : ℚ) : (expLo q : ℝ) ≤ Real.exp q := by
  unfold expLo
  split_ifs with h
  · rw [exp_eq_inv]
    push_cast
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by exact_mod_cast le_expHiP (-q))
  · exact expLoP_le q

/-- **`exp q ≤ expHi q`.** -/
theorem le_expHi (q : ℚ) : Real.exp q ≤ (expHi q : ℝ) := by
  unfold expHi
  split_ifs with h
  · rw [exp_eq_inv]
    push_cast
    exact one_div_le_one_div_of_le (by exact_mod_cast h.2) (by exact_mod_cast expLoP_le (-q))
  · exact le_expHiP q

/-- A fraction `c` with `expHi c ≤ a` lies below `log a`. -/
theorem le_log {a c : ℚ} (ha : 0 < a) (h : expHi c ≤ a) : (c : ℝ) ≤ Real.log a := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast ha)]
  exact (le_expHi c).trans (by exact_mod_cast h)

/-- A fraction `c` with `b ≤ expLo c` lies above `log b`. -/
theorem log_le {b c : ℚ} (hb : 0 < b) (h : b ≤ expLo c) : Real.log b ≤ c := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hb)]
  exact (by exact_mod_cast h : (b : ℝ) ≤ expLo c).trans (expLo_le c)

end ExpBounds

end Englib
