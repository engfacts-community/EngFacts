/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Water
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Wet steam (IAPWS-IF97 on the saturation line)

Boiling water and dry steam at the same temperature `T`, and their mix (wet steam). On the
saturation line the pressure `p_s(T)` is usually not a rational number, so the enthalpies there are
real numbers. They are bounded exactly: `p_s(T)` lies between two rational numbers, and a proved
bound on how fast the formula can change (a Lipschitz bound) does the rest.

Source: IAPWS R7-97(2012), see `Core.Water`. The enthalpy of the boiling liquid is Eq. (7) with
Table 3 at `p = p_s(T)`, and that of dry steam is Eq. (15) with Table 12 at `p = p_s(T)`.

## Main definitions

* `IF97.satLiquidEnthalpy T`, `IF97.satVaporEnthalpy T`: enthalpies on the saturation line.
* `IF97.wetEnthalpy T x`: enthalpy of wet steam with the dryness `x` (share of steam by mass).
* `IF97.Wet.Box`: exact data that bound `wetEnthalpy T x` (decidable).

## Main statements

* `IF97.polyEval_sub`: the Lipschitz bound of a sum of powers.
* `IF97.polyEvalQ_coeffs1`, `IF97.polyEvalQ_coeffs2`: at rational pressures, the formulas used here
  are exactly `rawEnthalpy1` and `rawEnthalpy2` of `Core.Water`.
* `IF97.Wet.Box.abs_sub_le`: **the wet steam enthalpy is within `err` of `center`**.

## Implementation notes

Valid from 273.15 K to 623.15 K, where the saturation line separates regions 1 and 2. Above
623.15 K the line lies in region 3, which is not included. The dryness `x` must be between 0
and 1.

## Tags

wet steam, saturation, dryness, quality, IAPWS-IF97
-/

namespace Englib

namespace IF97

/-! ### Sums of powers and their Lipschitz bound -/

/-- `Σ c a ^ k` for the list of pairs `(c, k)`, at a real `a`. -/
noncomputable def polyEval : List (ℚ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | c :: cs, a => c.1 * a ^ c.2 + polyEval cs a

/-- `Σ c a ^ k` at a rational `a`. -/
def polyEvalQ : List (ℚ × ℕ) → ℚ → ℚ
  | [], _ => 0
  | c :: cs, a => c.1 * a ^ c.2 + polyEvalQ cs a

/-- `Σ |c| k M ^ (k - 1)`: how fast `polyEval` can change while `|a| ≤ M`. -/
def polyLip : List (ℚ × ℕ) → ℚ → ℚ
  | [], _ => 0
  | c :: cs, M => |c.1| * c.2 * M ^ (c.2 - 1) + polyLip cs M

/-- At a rational point, both sums agree. -/
theorem polyEval_cast (cs : List (ℚ × ℕ)) (a : ℚ) : polyEval cs a = polyEvalQ cs a := by
  induction cs with
  | nil => simp [polyEval, polyEvalQ]
  | cons c cs ih =>
    rw [polyEval, polyEvalQ, ih]
    push_cast
    rfl

/-- The bound is not negative. -/
theorem polyLip_nonneg (cs : List (ℚ × ℕ)) {M : ℚ} (hM : 0 ≤ M) : 0 ≤ polyLip cs M := by
  induction cs with
  | nil => simp [polyLip]
  | cons c cs ih =>
    rw [polyLip]
    have : 0 ≤ |c.1| * c.2 * M ^ (c.2 - 1) := by positivity
    linarith

/-- **Lipschitz bound**: while `|a|, |b| ≤ M`, the sum changes by at most
`polyLip cs M * |a - b|`. -/
theorem polyEval_sub (cs : List (ℚ × ℕ)) {M : ℚ} {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |polyEval cs a - polyEval cs b| ≤ polyLip cs M * |a - b| := by
  induction cs with
  | nil => simp [polyEval, polyLip]
  | cons c cs ih =>
    have hm : max |a| |b| ^ (c.2 - 1) ≤ (M : ℝ) ^ (c.2 - 1) :=
      pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg a)) (max_le ha hb) _
    have h1 : |a ^ c.2 - b ^ c.2| ≤ |a - b| * c.2 * (M : ℝ) ^ (c.2 - 1) :=
      (abs_pow_sub_pow_le a b c.2).trans (mul_le_mul_of_nonneg_left hm (by positivity))
    have h2 : |(c.1 : ℝ) * (a ^ c.2 - b ^ c.2)| ≤
        |(c.1 : ℝ)| * (|a - b| * c.2 * M ^ (c.2 - 1)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have e : polyEval (c :: cs) a - polyEval (c :: cs) b =
        c.1 * (a ^ c.2 - b ^ c.2) + (polyEval cs a - polyEval cs b) := by
      rw [polyEval, polyEval]
      ring
    rw [e, polyLip]
    push_cast
    calc _ ≤ |(c.1 : ℝ) * (a ^ c.2 - b ^ c.2)| + |polyEval cs a - polyEval cs b| := abs_add_le _ _
      _ ≤ |(c.1 : ℝ)| * (|a - b| * c.2 * M ^ (c.2 - 1)) + polyLip cs M * |a - b| :=
        add_le_add h2 ih
      _ = _ := by ring

/-- A map with a common factor, as a sum of powers. -/
theorem polyEvalQ_map {α : Type} (l : List α) (k : ℚ) (f : α → ℚ) (e : α → ℕ) (a : ℚ) :
    polyEvalQ (l.map fun t => (k * f t, e t)) a = k * (l.map fun t => f t * a ^ e t).sum := by
  induction l with
  | nil => simp [polyEvalQ]
  | cons t l ih =>
    rw [List.map_cons, polyEvalQ, ih, List.map_cons, List.sum_cons]
    ring

/-! ### The two enthalpies as sums of powers of the pressure -/

/-- Region 1, Eq. (7) with Table 3: the enthalpy at temperature `T` as `Σ c (7.1 - π) ^ I`. -/
def coeffs1 (T : ℚ) : List (ℚ × ℕ) :=
  region1.map fun t =>
    (1386 / T * gasConstant * T * (t.n * t.J * (1386 / T - 1222 / 1000) ^ (t.J - 1)), t.I.toNat)

/-- Region 2, Eq. (15) with Table 12: the enthalpy at temperature `T` as `Σ c π ^ I`; the first
term is the ideal-gas part, which does not depend on the pressure. -/
def coeffs2 (T : ℚ) : List (ℚ × ℕ) :=
  (540 / T * gasConstant * T *
      (region2Ideal.map fun t => t.n * t.J * (540 / T) ^ (t.J - 1)).sum, 0) ::
    region2.map fun t =>
      (540 / T * gasConstant * T * (t.n * t.J * (540 / T - 1 / 2) ^ (t.J - 1)), t.I.toNat)

/-- **At a rational pressure, the sum of powers is `rawEnthalpy1`.** -/
theorem polyEvalQ_coeffs1 (p T : ℚ) :
    polyEvalQ (coeffs1 T) (71 / 10 - p / (1653 / 100)) = rawEnthalpy1 p T := by
  have hI : ∀ t ∈ region1, 0 ≤ t.I := by decide
  rw [coeffs1, polyEvalQ_map, rawEnthalpy1, gammaTau1]
  have e : (region1.map fun t => t.n * t.J * (1386 / T - 1222 / 1000) ^ (t.J - 1) *
      (71 / 10 - p / (1653 / 100)) ^ t.I.toNat) =
      region1.map fun t => t.n * (71 / 10 - p / (1653 / 100)) ^ t.I * t.J *
        (1386 / T - 1222 / 1000) ^ (t.J - 1) := by
    refine List.map_congr_left fun t ht => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hI t ht)]
    ring
  rw [e]
  ring

/-- **At a rational pressure, the sum of powers is `rawEnthalpy2`.** -/
theorem polyEvalQ_coeffs2 (p T : ℚ) : polyEvalQ (coeffs2 T) p = rawEnthalpy2 p T := by
  have hI : ∀ t ∈ region2, 0 ≤ t.I := by decide
  rw [coeffs2, polyEvalQ, polyEvalQ_map, rawEnthalpy2, gammaTau2]
  have e : (region2.map fun t => t.n * t.J * (540 / T - 1 / 2) ^ (t.J - 1) * p ^ t.I.toNat) =
      region2.map fun t => t.n * p ^ t.I * t.J * (540 / T - 1 / 2) ^ (t.J - 1) := by
    refine List.map_congr_left fun t ht => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hI t ht)]
    ring
  rw [e]
  ring

/-! ### Wet steam -/

/-- **Enthalpy of boiling water** at `T`, kJ/kg: Eq. (7) at `p = p_s(T)`. -/
noncomputable def satLiquidEnthalpy (T : ℚ) : ℝ :=
  polyEval (coeffs1 T) (71 / 10 - satPressure T / (1653 / 100))

/-- **Enthalpy of dry steam** at `T`, kJ/kg: Eq. (15) at `p = p_s(T)`. -/
noncomputable def satVaporEnthalpy (T : ℚ) : ℝ := polyEval (coeffs2 T) (satPressure T)

/-- **Enthalpy of wet steam** at `T` with the dryness `x` (share of steam by mass), kJ/kg. -/
noncomputable def wetEnthalpy (T x : ℚ) : ℝ :=
  (1 - x) * satLiquidEnthalpy T + x * satVaporEnthalpy T

namespace Wet

/-- `lo ≤ satBeta T`, from rationals only (see `le_satBeta`). -/
def Below (T lo : ℚ) : Prop :=
  0 ≤ lo ∧ 0 ≤ 2 * coefC T + lo * coefB T ∧ lo ^ 2 * disc T ≤ (2 * coefC T + lo * coefB T) ^ 2

/-- `satBeta T ≤ hi`, from rationals only (see `satBeta_le`). -/
def Above (T hi : ℚ) : Prop :=
  0 ≤ hi ∧ (2 * coefC T + hi * coefB T ≤ 0 ∨ (2 * coefC T + hi * coefB T) ^ 2 ≤ hi ^ 2 * disc T)

instance (T lo : ℚ) : Decidable (Below T lo) := by unfold Below; infer_instance

instance (T hi : ℚ) : Decidable (Above T hi) := by unfold Above; infer_instance

/-- Width, in `7.1 - π`, of the pressure interval `pc ± w`. -/
def w1 (w : ℚ) : ℚ := w / (1653 / 100)

/-- Centre, in `7.1 - π`. -/
def a1 (pc : ℚ) : ℚ := 71 / 10 - pc / (1653 / 100)

/-- Centre of the bounds of the wet enthalpy. -/
def center (T x pc : ℚ) : ℚ :=
  (1 - x) * polyEvalQ (coeffs1 T) (a1 pc) + x * polyEvalQ (coeffs2 T) pc

/-- Half width of the bounds of the wet enthalpy. -/
def err (T x pc w : ℚ) : ℚ :=
  (1 - x) * (polyLip (coeffs1 T) (|a1 pc| + w1 w) * w1 w) + x * (polyLip (coeffs2 T) (|pc| + w) * w)

/-- **Exact data that bound the wet steam enthalpy**: `T` in range, the saturation pressure between
`lo ^ 4` and `hi ^ 4`, inside `pc ± w`, and the dryness between 0 and 1. -/
def Box (T x lo hi pc w : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 62315 / 100 ∧ SatOk T ∧ Below T lo ∧ Above T hi ∧ 0 ≤ w ∧
    pc - w ≤ lo ^ 4 ∧ hi ^ 4 ≤ pc + w ∧ 0 ≤ x ∧ x ≤ 1

instance (T x lo hi pc w : ℚ) : Decidable (Box T x lo hi pc w) := by unfold Box; infer_instance

/-- The saturation pressure is within `w` of `pc`. -/
theorem Box.pressure {T x lo hi pc w : ℚ} (h : Box T x lo hi pc w) :
    |satPressure T - pc| ≤ w := by
  obtain ⟨-, -, hs, ⟨hl0, hl1, hl2⟩, ⟨hh0, hh1⟩, -, h1, h2, -⟩ := h
  have b1 := le_satBeta hs hl0 hl1 hl2
  have b2 := satBeta_le hs hh0 hh1
  have p1 : (lo : ℝ) ^ 4 ≤ satPressure T := pow_le_pow_left₀ (by exact_mod_cast hl0) b1 4
  have p2 : satPressure T ≤ (hi : ℝ) ^ 4 := pow_le_pow_left₀ (satBeta_nonneg hs) b2 4
  have q1 : ((pc - w : ℚ) : ℝ) ≤ ((lo ^ 4 : ℚ) : ℝ) := by exact_mod_cast h1
  have q2 : ((hi ^ 4 : ℚ) : ℝ) ≤ ((pc + w : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at q1 q2
  rw [abs_le]
  constructor <;> linarith

/-- **The wet steam enthalpy is within `err` of `center`.** -/
theorem Box.abs_sub_le {T x lo hi pc w : ℚ} (h : Box T x lo hi pc w) :
    |wetEnthalpy T x - center T x pc| ≤ err T x pc w := by
  have hp := h.pressure
  have hw : (0 : ℝ) ≤ w := by exact_mod_cast h.2.2.2.2.2.1
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h.2.2.2.2.2.2.2.2.1
  have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast h.2.2.2.2.2.2.2.2.2
  -- liquid
  set A : ℝ := 71 / 10 - satPressure T / (1653 / 100)
  have hA : |A - (a1 pc : ℚ)| ≤ (w1 w : ℚ) := by
    have e : A - (a1 pc : ℚ) = -((satPressure T - pc) / (1653 / 100)) := by
      simp only [A, a1]
      push_cast
      ring
    rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1653 / 100), w1]
    push_cast
    exact div_le_div_of_nonneg_right hp (by norm_num)
  have hw1 : (0 : ℝ) ≤ (w1 w : ℚ) := by
    rw [w1]; push_cast; positivity
  have hM1a : |A| ≤ ((|a1 pc| + w1 w : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_abs_le_abs_sub A (a1 pc : ℝ)
    linarith
  have hM1b : |((a1 pc : ℚ) : ℝ)| ≤ ((|a1 pc| + w1 w : ℚ) : ℝ) := by
    push_cast
    linarith
  have L1 := polyEval_sub (coeffs1 T) hM1a hM1b
  have L1n : (0 : ℝ) ≤ (polyLip (coeffs1 T) (|a1 pc| + w1 w) : ℚ) := by
    exact_mod_cast polyLip_nonneg _
      (add_nonneg (abs_nonneg _) (div_nonneg h.2.2.2.2.2.1 (by norm_num)))
  have E1 : |satLiquidEnthalpy T - (polyEvalQ (coeffs1 T) (a1 pc) : ℚ)| ≤
      (polyLip (coeffs1 T) (|a1 pc| + w1 w) : ℚ) * (w1 w : ℚ) := by
    rw [← polyEval_cast]
    exact L1.trans (mul_le_mul_of_nonneg_left hA L1n)
  -- steam
  have hM2a : |satPressure T| ≤ ((|pc| + w : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_abs_le_abs_sub (satPressure T) (pc : ℝ)
    linarith
  have hM2b : |((pc : ℚ) : ℝ)| ≤ ((|pc| + w : ℚ) : ℝ) := by
    push_cast
    linarith
  have L2 := polyEval_sub (coeffs2 T) hM2a hM2b
  have L2n : (0 : ℝ) ≤ (polyLip (coeffs2 T) (|pc| + w) : ℚ) := by
    exact_mod_cast polyLip_nonneg _ (add_nonneg (abs_nonneg _) h.2.2.2.2.2.1)
  have E2 : |satVaporEnthalpy T - (polyEvalQ (coeffs2 T) pc : ℚ)| ≤
      (polyLip (coeffs2 T) (|pc| + w) : ℚ) * (w : ℝ) := by
    rw [← polyEval_cast]
    exact L2.trans (mul_le_mul_of_nonneg_left hp L2n)
  -- mix
  have e : wetEnthalpy T x - (center T x pc : ℚ) =
      (1 - x) * (satLiquidEnthalpy T - (polyEvalQ (coeffs1 T) (a1 pc) : ℚ)) +
        x * (satVaporEnthalpy T - (polyEvalQ (coeffs2 T) pc : ℚ)) := by
    rw [wetEnthalpy, center]
    push_cast
    ring
  rw [e, err]
  push_cast
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - x)]
    exact mul_le_mul_of_nonneg_left E1 (by linarith)
  · rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left E2 hx0

end Wet

end IF97

end Englib
