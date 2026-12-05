/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Floor

/-!
# Exact bounds for sine, cosine and π

Fractions that a checker can compute exactly and that lie below or above `sin c`, `cos c` and
`π`. They let interval checks use angles: the components of a force, the projection of a member,
the phase of an alternating current, the position of a crank.

## Main definitions

* `TrigBounds.piLo`, `TrigBounds.piHi`: fractions below and above `π` (20 decimals).
* `TrigBounds.sinSum r`, `TrigBounds.cosSum r`: Taylor sums of `sin r` and `cos r`.
* `TrigBounds.reduce c`: `c` minus a whole number of turns `2 piLo`, to keep the sums small.
* `TrigBounds.sinApprox c`, `TrigBounds.cosApprox c`: a value and an error bound.

## Main statements

* `TrigBounds.piLo_lt`, `TrigBounds.lt_piHi`: **`piLo < π < piHi`**.
* `TrigBounds.abs_sin_sub_le`, `TrigBounds.abs_cos_sub_le`: **`|sin c − value| ≤ error`** and the
  same for `cos`, for every fraction `c` whose reduced angle is small enough (else the bound is
  the trivial one, `1`).

## Implementation notes

Both sums come from the series of `exp (r i)` with 40 terms, and its error bound
`Complex.exp_bound'` (valid when `|r| ≤ 20.5`). The angle is first reduced by whole turns, using
`piLo`; the error of `piLo` (at most `10⁻²⁰`) is added for each turn. For an angle of a few turns
the error is about `10⁻¹⁹`.

## Tags

sine, cosine, pi, Taylor series, interval arithmetic, verified bounds
-/

open Finset

namespace Englib

namespace TrigBounds

/-- A fraction below `π`: `3.14159265358979323846` (Mathlib `Real.pi_gt_d20`). -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20

/-- A fraction above `π`: `3.14159265358979323847` (Mathlib `Real.pi_lt_d20`). -/
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

/-- **`piLo < π`.** -/
theorem piLo_lt : (piLo : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  simp only [piLo]
  push_cast
  norm_num at h ⊢
  linarith

/-- **`π < piHi`.** -/
theorem lt_piHi : Real.pi < (piHi : ℝ) := by
  have h := Real.pi_lt_d20
  simp only [piHi]
  push_cast
  norm_num at h ⊢
  linarith

/-- Number of Taylor terms. -/
def terms : ℕ := 40

/-- Real and imaginary parts of `iᵐ`. -/
def ipow : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | m + 1 => (-(ipow m).2, (ipow m).1)

lemma I_pow (m : ℕ) : Complex.I ^ m = ⟨((ipow m).1 : ℝ), ((ipow m).2 : ℝ)⟩ := by
  induction m with
  | zero => apply Complex.ext <;> simp [ipow]
  | succ m ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;> simp [ipow]

/-- Taylor sum of `cos r`: the real part of `∑ (r i)ᵐ / m!`. -/
def cosSum (r : ℚ) : ℚ := ∑ m ∈ range terms, r ^ m / m.factorial * (ipow m).1

/-- Taylor sum of `sin r`: the imaginary part of `∑ (r i)ᵐ / m!`. -/
def sinSum (r : ℚ) : ℚ := ∑ m ∈ range terms, r ^ m / m.factorial * (ipow m).2

/-- Error bound of both sums: `2 |r|ⁿ / n!`. -/
def tail (r : ℚ) : ℚ := |r| ^ terms / terms.factorial * 2

lemma sum_eq (r : ℚ) : ∑ m ∈ range terms, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
    ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩ := by
  apply Complex.ext
  · rw [Complex.re_sum]
    simp only [cosSum]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow, I_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, mul_comm, mul_div_assoc, ← Complex.ofReal_div]
    rw [Complex.re_mul_ofReal]
    ring
  · rw [Complex.im_sum]
    simp only [sinSum]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow, I_pow, ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, mul_comm, mul_div_assoc, ← Complex.ofReal_div]
    rw [Complex.im_mul_ofReal]
    ring

lemma norm_exp_sub_le {r : ℚ} (hr : |r| / (terms + 1) ≤ 1 / 2) :
    ‖Complex.exp ((r : ℝ) * Complex.I) - ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩‖ ≤ (tail r : ℝ) := by
  have hn : ‖((r : ℝ) : ℂ) * Complex.I‖ = |(r : ℝ)| := by simp
  have hx : ‖((r : ℝ) : ℂ) * Complex.I‖ / (terms.succ : ℝ) ≤ 1 / 2 := by
    rw [hn]
    have : ((|r| / (terms + 1) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hr
    push_cast at this
    simpa using this
  have h := Complex.exp_bound' hx
  rw [hn] at h
  have e : ∑ m ∈ range terms, (((r : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩ := by
    rw [← sum_eq]
    simp
  rw [e] at h
  simpa [tail] using h

/-- Error of the sine sum. -/
lemma abs_sin_sub_sinSum {r : ℚ} (hr : |r| / (terms + 1) ≤ 1 / 2) :
    |Real.sin r - (sinSum r : ℝ)| ≤ (tail r : ℝ) := by
  have h := norm_exp_sub_le hr
  rw [← Complex.exp_ofReal_mul_I_im]
  refine le_trans ?_ h
  have := Complex.abs_im_le_norm
    (Complex.exp ((r : ℝ) * Complex.I) - ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩)
  simpa using this

/-- Error of the cosine sum. -/
lemma abs_cos_sub_cosSum {r : ℚ} (hr : |r| / (terms + 1) ≤ 1 / 2) :
    |Real.cos r - (cosSum r : ℝ)| ≤ (tail r : ℝ) := by
  have h := norm_exp_sub_le hr
  rw [← Complex.exp_ofReal_mul_I_re]
  refine le_trans ?_ h
  have := Complex.abs_re_le_norm
    (Complex.exp ((r : ℝ) * Complex.I) - ⟨(cosSum r : ℝ), (sinSum r : ℝ)⟩)
  simpa using this

/-- The sums computed fast, one term from the previous one: after `n` steps, the term
`rⁿ / n!`, `iⁿ`, and the cosine and sine sums of `n` terms. -/
def series (r : ℚ) : ℕ → ℚ × (ℚ × ℚ) × ℚ × ℚ
  | 0 => (1, (1, 0), 0, 0)
  | n + 1 =>
    let p := series r n
    (p.1 * r / (n + 1), (-p.2.1.2, p.2.1.1), p.2.2.1 + p.1 * p.2.1.1, p.2.2.2 + p.1 * p.2.1.2)

lemma series_eq (r : ℚ) (n : ℕ) : series r n = (r ^ n / n.factorial, ipow n,
    ∑ m ∈ range n, r ^ m / m.factorial * (ipow m).1,
    ∑ m ∈ range n, r ^ m / m.factorial * (ipow m).2) := by
  induction n with
  | zero => simp [series, ipow]
  | succ n ih =>
    rw [series, ih]
    simp only [sum_range_succ, ipow, Nat.factorial_succ, Prod.mk.injEq, and_true]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    ring

lemma series_cos (r : ℚ) : (series r terms).2.2.1 = cosSum r := by rw [series_eq]; rfl

lemma series_sin (r : ℚ) : (series r terms).2.2.2 = sinSum r := by rw [series_eq]; rfl

/-- Number of whole turns in `c` (nearest whole number to `c / (2 piLo)`). -/
def turns (c : ℚ) : ℤ := round (c / (2 * piLo))

/-- `c` minus its whole turns, measured with `piLo`. -/
def reduce (c : ℚ) : ℚ := c - turns c * (2 * piLo)

/-- Error added by measuring the turns with `piLo`: `2 |k| (piHi − piLo)`. -/
def turnError (c : ℚ) : ℚ := 2 * |(turns c : ℚ)| * (piHi - piLo)

lemma abs_reduce_sub_le (c : ℚ) :
    |((reduce c : ℚ) : ℝ) - ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi))| ≤ (turnError c : ℝ) := by
  have h1 := piLo_lt
  have h2 := lt_piHi
  simp only [reduce, turnError]
  push_cast
  rw [show (c : ℝ) - (turns c : ℝ) * (2 * (piLo : ℝ)) - ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi))
    = 2 * (turns c : ℝ) * (Real.pi - piLo) by ring, abs_mul, abs_mul, abs_two,
    abs_of_pos (by linarith : (0 : ℝ) < Real.pi - piLo)]
  have : (0 : ℝ) ≤ 2 * |(turns c : ℝ)| := by positivity
  nlinarith

/-- The reduced angle is small enough for the sums. -/
def small (c : ℚ) : Bool := decide (|reduce c| / (terms + 1) ≤ 1 / 2)

/-- Sine of `c`: a value and an error bound (`(0, 1)` when the angle is not small enough). -/
def sinApprox (c : ℚ) : ℚ × ℚ :=
  if small c then ((series (reduce c) terms).2.2.2, tail (reduce c) + turnError c) else (0, 1)

/-- Cosine of `c`: a value and an error bound (`(0, 1)` when the angle is not small enough). -/
def cosApprox (c : ℚ) : ℚ × ℚ :=
  if small c then ((series (reduce c) terms).2.2.1, tail (reduce c) + turnError c) else (0, 1)

/-- **`|sin c − value| ≤ error`.** -/
theorem abs_sin_sub_le (c : ℚ) : |Real.sin c - ((sinApprox c).1 : ℝ)| ≤ (sinApprox c).2 := by
  unfold sinApprox
  split_ifs with h
  · have hs : |reduce c| / (terms + 1) ≤ 1 / 2 := of_decide_eq_true h
    have e : Real.sin c = Real.sin ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) :=
      (Real.sin_sub_int_mul_two_pi _ _).symm
    have hl := Real.abs_sin_sub_sin_le ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) (reduce c)
    have hr := abs_reduce_sub_le c
    rw [abs_sub_comm] at hr
    have ht := abs_sin_sub_sinSum hs
    rw [series_sin]
    push_cast
    rw [e]
    calc |Real.sin ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - (sinSum (reduce c) : ℝ)|
        ≤ |Real.sin ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - Real.sin (reduce c)| +
          |Real.sin (reduce c) - (sinSum (reduce c) : ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · simpa using Real.abs_sin_le_one c

/-- **`|cos c − value| ≤ error`.** -/
theorem abs_cos_sub_le (c : ℚ) : |Real.cos c - ((cosApprox c).1 : ℝ)| ≤ (cosApprox c).2 := by
  unfold cosApprox
  split_ifs with h
  · have hs : |reduce c| / (terms + 1) ≤ 1 / 2 := of_decide_eq_true h
    have e : Real.cos c = Real.cos ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) :=
      (Real.cos_sub_int_mul_two_pi _ _).symm
    have hl := Real.abs_cos_sub_cos_le ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) (reduce c)
    have hr := abs_reduce_sub_le c
    rw [abs_sub_comm] at hr
    have ht := abs_cos_sub_cosSum hs
    rw [series_cos]
    push_cast
    rw [e]
    calc |Real.cos ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - (cosSum (reduce c) : ℝ)|
        ≤ |Real.cos ((c : ℝ) - (turns c : ℝ) * (2 * Real.pi)) - Real.cos (reduce c)| +
          |Real.cos (reduce c) - (cosSum (reduce c) : ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · simpa using Real.abs_cos_le_one c

end TrigBounds

end Englib
