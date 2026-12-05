/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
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
* `TrigBounds.atanLo c`, `TrigBounds.atanHi c`, `TrigBounds.asinLo c`, `TrigBounds.asinHi c`:
  fractions below and above `arctan c` and `arcsin c`.

## Main statements

* `TrigBounds.piLo_lt`, `TrigBounds.lt_piHi`: **`piLo < π < piHi`**.
* `TrigBounds.abs_sin_sub_le`, `TrigBounds.abs_cos_sub_le`: **`|sin c − value| ≤ error`** and the
  same for `cos`, for every fraction `c` whose reduced angle is small enough (else the bound is
  the trivial one, `1`).
* `TrigBounds.atanLo_le`, `TrigBounds.le_atanHi`, `TrigBounds.asinLo_le`, `TrigBounds.le_asinHi`:
  **the bounds of `arctan` and `arcsin` are right**.

## Implementation notes

Both sums come from the series of `exp (r i)` with 40 terms, and its error bound
`Complex.exp_bound'` (valid when `|r| ≤ 20.5`). The angle is first reduced by whole turns, using
`piLo`; the error of `piLo` (at most `10⁻²⁰`) is added for each turn. For an angle of a few turns
the error is about `10⁻¹⁹`.

For `arctan c` and `arcsin c` a guess `g` is found in floating point, then checked: `g` is below
`arctan c` when `tan g ≤ c` (as `arctan` grows and undoes `tan` on `(−π/2, π/2)`), and `tan g ≤ c`
is checked with the bounds of `sin g` and `cos g`. When a check fails, the bound falls back to
`±piHi / 2`, which is always right. So the bounds are within about `10⁻⁹` when the check passes.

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

/-- A fraction below `sin g`. -/
def sinLo (g : ℚ) : ℚ := (sinApprox g).1 - (sinApprox g).2

/-- A fraction above `sin g`. -/
def sinHi (g : ℚ) : ℚ := (sinApprox g).1 + (sinApprox g).2

/-- A fraction below `cos g`. -/
def cosLo (g : ℚ) : ℚ := (cosApprox g).1 - (cosApprox g).2

/-- A fraction above `cos g`. -/
def cosHi (g : ℚ) : ℚ := (cosApprox g).1 + (cosApprox g).2

lemma sinLo_le (g : ℚ) : (sinLo g : ℝ) ≤ Real.sin g := by
  have := abs_le.1 (abs_sin_sub_le g); simp only [sinLo]; push_cast; linarith

lemma le_sinHi (g : ℚ) : Real.sin g ≤ (sinHi g : ℝ) := by
  have := abs_le.1 (abs_sin_sub_le g); simp only [sinHi]; push_cast; linarith

lemma cosLo_le (g : ℚ) : (cosLo g : ℝ) ≤ Real.cos g := by
  have := abs_le.1 (abs_cos_sub_le g); simp only [cosLo]; push_cast; linarith

lemma le_cosHi (g : ℚ) : Real.cos g ≤ (cosHi g : ℝ) := by
  have := abs_le.1 (abs_cos_sub_le g); simp only [cosHi]; push_cast; linarith

/-- `|g| < π / 2` from `|g| < piLo / 2`. -/
lemma mem_half {g : ℚ} (h : |g| < piLo / 2) : -(Real.pi / 2) < g ∧ (g : ℝ) < Real.pi / 2 := by
  have h1 := piLo_lt
  have h2 : |(g : ℝ)| < (piLo : ℝ) / 2 := by exact_mod_cast h
  have := abs_lt.1 h2
  constructor <;> linarith [this.1, this.2]

/-- `|g| ≤ π / 2` from `|g| ≤ piLo / 2`. -/
lemma mem_half_le {g : ℚ} (h : |g| ≤ piLo / 2) : -(Real.pi / 2) ≤ g ∧ (g : ℝ) ≤ Real.pi / 2 := by
  have h1 := piLo_lt
  have h2 : |(g : ℝ)| ≤ (piLo : ℝ) / 2 := by exact_mod_cast h
  have := abs_le.1 h2
  constructor <;> linarith [this.1, this.2]

/-- `g` is shown below `arctan c`. -/
def tanBelow (g c : ℚ) : Prop := |g| < piLo / 2 ∧ sinHi g ≤ c * (if 0 ≤ c then cosLo g else cosHi g)

/-- `g` is shown above `arctan c`. -/
def tanAbove (g c : ℚ) : Prop := |g| < piLo / 2 ∧ c * (if 0 ≤ c then cosHi g else cosLo g) ≤ sinLo g

instance (g c : ℚ) : Decidable (tanBelow g c) := by unfold tanBelow; infer_instance

instance (g c : ℚ) : Decidable (tanAbove g c) := by unfold tanAbove; infer_instance

lemma le_arctan {g c : ℚ} (h : tanBelow g c) : (g : ℝ) ≤ Real.arctan c := by
  obtain ⟨h1, h2⟩ := mem_half h.1
  have hc : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hs : Real.sin g ≤ c * Real.cos g := by
    refine (le_sinHi g).trans ?_
    have h3 : ((sinHi g : ℚ) : ℝ) ≤ ((c * (if 0 ≤ c then cosLo g else cosHi g) : ℚ) : ℝ) := by
      exact_mod_cast h.2
    refine h3.trans ?_
    split_ifs with h0
    · push_cast
      exact mul_le_mul_of_nonneg_left (cosLo_le g) (by exact_mod_cast h0)
    · push_cast
      exact mul_le_mul_of_nonpos_left (le_cosHi g) (by exact_mod_cast (not_le.1 h0).le)
  have ht : Real.tan g ≤ c := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]
    exact hs
  calc (g : ℝ) = Real.arctan (Real.tan g) := (Real.arctan_tan h1 h2).symm
    _ ≤ Real.arctan c := Real.arctan_strictMono.monotone ht

lemma arctan_le {g c : ℚ} (h : tanAbove g c) : Real.arctan c ≤ g := by
  obtain ⟨h1, h2⟩ := mem_half h.1
  have hc : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hs : c * Real.cos g ≤ Real.sin g := by
    refine le_trans ?_ (sinLo_le g)
    have h3 : ((c * (if 0 ≤ c then cosHi g else cosLo g) : ℚ) : ℝ) ≤ ((sinLo g : ℚ) : ℝ) := by
      exact_mod_cast h.2
    refine le_trans ?_ h3
    split_ifs with h0
    · push_cast
      exact mul_le_mul_of_nonneg_left (le_cosHi g) (by exact_mod_cast h0)
    · push_cast
      exact mul_le_mul_of_nonpos_left (cosLo_le g) (by exact_mod_cast (not_le.1 h0).le)
  have ht : (c : ℝ) ≤ Real.tan g := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc]
    exact hs
  calc Real.arctan c ≤ Real.arctan (Real.tan g) := Real.arctan_strictMono.monotone ht
    _ = g := Real.arctan_tan h1 h2

/-- A fraction near `x` (a floating-point guess), shifted by `shift` and kept to 12 decimals. -/
def guess (x shift : Float) : ℚ := (((x + shift) * 1e12).floor.toInt64.toInt : ℚ) / 10 ^ 12

/-- `c` as a floating-point number (for guesses only). The numerator and denominator are first cut
to about 60 bits, so that fractions with huge numbers do not overflow. -/
def toFloat (c : ℚ) : Float :=
  let n := c.num.natAbs
  let sn := n.log2 - 60
  let sd := c.den.log2 - 60
  let f := (Float.ofNat (n >>> sn) / Float.ofNat (c.den >>> sd)).scaleB ((sn : Int) - sd)
  if c.num < 0 then -f else f

/-- A guess below `arctan c`. -/
def atanGuessLo (c : ℚ) : ℚ := guess (Float.atan (toFloat c)) (-1e-9)

/-- A guess above `arctan c`. -/
def atanGuessHi (c : ℚ) : ℚ := guess (Float.atan (toFloat c)) 1e-9

/-- A fraction below `arctan c` (checked; `−piHi / 2` when the check fails). -/
def atanLo (c : ℚ) : ℚ := if tanBelow (atanGuessLo c) c then atanGuessLo c else -(piHi / 2)

/-- A fraction above `arctan c` (checked; `piHi / 2` when the check fails). -/
def atanHi (c : ℚ) : ℚ := if tanAbove (atanGuessHi c) c then atanGuessHi c else piHi / 2

/-- **`atanLo c ≤ arctan c`.** -/
theorem atanLo_le (c : ℚ) : (atanLo c : ℝ) ≤ Real.arctan c := by
  unfold atanLo
  split_ifs with h
  · exact le_arctan h
  · have := Real.neg_pi_div_two_lt_arctan c
    have := lt_piHi
    push_cast
    linarith

/-- **`arctan c ≤ atanHi c`.** -/
theorem le_atanHi (c : ℚ) : Real.arctan c ≤ (atanHi c : ℝ) := by
  unfold atanHi
  split_ifs with h
  · exact arctan_le h
  · have := Real.arctan_lt_pi_div_two c
    have := lt_piHi
    push_cast
    linarith

/-- `g` is shown below `arcsin c`. -/
def sinBelow (g c : ℚ) : Prop := |g| ≤ piLo / 2 ∧ sinHi g ≤ c

/-- `g` is shown above `arcsin c`. -/
def sinAbove (g c : ℚ) : Prop := |g| ≤ piLo / 2 ∧ c ≤ sinLo g

instance (g c : ℚ) : Decidable (sinBelow g c) := by unfold sinBelow; infer_instance

instance (g c : ℚ) : Decidable (sinAbove g c) := by unfold sinAbove; infer_instance

/-- A guess below `arcsin c`. -/
def asinGuessLo (c : ℚ) : ℚ := guess (Float.asin (toFloat c)) (-1e-9)

/-- A guess above `arcsin c`. -/
def asinGuessHi (c : ℚ) : ℚ := guess (Float.asin (toFloat c)) 1e-9

/-- A fraction below `arcsin c` (checked; `−piHi / 2` when the check fails). -/
def asinLo (c : ℚ) : ℚ := if sinBelow (asinGuessLo c) c then asinGuessLo c else -(piHi / 2)

/-- A fraction above `arcsin c` (checked; `piHi / 2` when the check fails). -/
def asinHi (c : ℚ) : ℚ := if sinAbove (asinGuessHi c) c then asinGuessHi c else piHi / 2

/-- **`asinLo c ≤ arcsin c`.** -/
theorem asinLo_le (c : ℚ) : (asinLo c : ℝ) ≤ Real.arcsin c := by
  unfold asinLo
  split_ifs with h
  · obtain ⟨h1, h2⟩ := mem_half_le h.1
    calc ((asinGuessLo c : ℚ) : ℝ) = Real.arcsin (Real.sin (asinGuessLo c)) :=
          (Real.arcsin_sin h1 h2).symm
      _ ≤ Real.arcsin c := Real.arcsin_le_arcsin ((le_sinHi _).trans (by exact_mod_cast h.2))
  · have := Real.neg_pi_div_two_le_arcsin c
    have := lt_piHi
    push_cast
    linarith

/-- **`arcsin c ≤ asinHi c`.** -/
theorem le_asinHi (c : ℚ) : Real.arcsin c ≤ (asinHi c : ℝ) := by
  unfold asinHi
  split_ifs with h
  · obtain ⟨h1, h2⟩ := mem_half_le h.1
    calc Real.arcsin c ≤ Real.arcsin (Real.sin (asinGuessHi c)) :=
          Real.arcsin_le_arcsin ((by exact_mod_cast h.2 : (c : ℝ) ≤ sinLo _).trans (sinLo_le _))
      _ = asinGuessHi c := Real.arcsin_sin h1 h2
  · have := Real.arcsin_le_pi_div_two c
    have := lt_piHi
    push_cast
    linarith

end TrigBounds

end Englib
