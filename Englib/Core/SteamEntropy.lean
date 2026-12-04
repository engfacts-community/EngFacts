/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.LogBounds
import Englib.Core.SteamBalance

/-!
# Entropy of water and steam, and the second law for turbines

Entropy of liquid water (region 1), steam (region 2) and wet steam, from IAPWS-IF97 (see
`Core.Water`), with exact bounds. Then the **second law** for a turbine that exchanges no heat: the
entropy of the steam cannot fall. A turbine that claims more power than that allows is impossible,
and its check fails.

Source: IAPWS R7-97(2012), Table 3 (`s / R = τ γ_τ - γ`) for region 1 and Table 12 for region 2.
The sums are written term by term as `Σ c a ^ I`; the results are checked against the entropies of
Tables 5 and 15 of the release in `Tests/Water.lean`.

## Main definitions

* `IF97.entropy1`, `IF97.entropy2`: entropy of liquid water and of steam, kJ/(kg K).
* `IF97.wetEntropy T x`: entropy of wet steam.
* `SteamBalance.Turbine.SecondLaw`, `SteamBalance.WetTurbine.SecondLaw`: exact checks that the
  entropy rises from inlet to outlet.

## Main statements

* `IF97.entropy2_mem`: exact bounds of the steam entropy at a rational point.
* `IF97.Wet.wetEntropy_mem`: exact bounds of the wet steam entropy.
* `SteamBalance.Turbine.SecondLaw.le`, `SteamBalance.WetTurbine.SecondLaw.le`: **the entropy does
  not fall**: the claimed outlet is physically possible for a turbine without heat exchange.

## Implementation notes

Only steam (region 2) needs a logarithm (`- R log p`); it is bounded by `Core.LogBounds`. The
second-law check refuses a turbine whose outlet entropy is lower than its inlet entropy, and also
one too close to call with these bounds.

## Tags

entropy, second law, turbine, IAPWS-IF97
-/

namespace Englib

namespace IF97

/-! ### Entropy formulas -/

/-- Region 1, Table 3: `s = R (τ γ_τ - γ)`, as `Σ c (7.1 - π) ^ I` with
`c = R n (τ - 1.222) ^ (J - 1) (τ J - (τ - 1.222))`. -/
def coeffsS1 (T : ℚ) : List (ℚ × ℕ) :=
  region1.map fun t =>
    (gasConstant * t.n * (1386 / T - 1222 / 1000) ^ (t.J - 1) *
      (1386 / T * t.J - (1386 / T - 1222 / 1000)), t.I.toNat)

/-- Region 2, Table 12 without the term `- R log π`: the ideal-gas part gives the constant
`R Σ n° τ ^ J° (J° - 1)`, the residual part `Σ c π ^ I` with `c = R n (τ - 0.5) ^ (J - 1) (τ J -
(τ - 0.5))`. -/
def coeffsS2 (T : ℚ) : List (ℚ × ℕ) :=
  (gasConstant * (region2Ideal.map fun t => t.n * (540 / T) ^ t.J * (t.J - 1)).sum, 0) ::
    region2.map fun t =>
      (gasConstant * t.n * (540 / T - 1 / 2) ^ (t.J - 1) *
        (540 / T * t.J - (540 / T - 1 / 2)), t.I.toNat)

/-- **Entropy of liquid water** (region 1), kJ/(kg K). -/
noncomputable def entropy1 (p : ℝ) (T : ℚ) : ℝ := polyEval (coeffsS1 T) (71 / 10 - p / (1653 / 100))

/-- **Entropy of steam** (region 2), kJ/(kg K). -/
noncomputable def entropy2 (p : ℝ) (T : ℚ) : ℝ := polyEval (coeffsS2 T) p - gasConstant * Real.log p

/-- Entropy of liquid water at a rational point: exact. -/
def rawEntropy1 (p T : ℚ) : ℚ := polyEvalQ (coeffsS1 T) (71 / 10 - p / (1653 / 100))

/-- At a rational point, `entropy1` is `rawEntropy1`. -/
theorem entropy1_eq (p T : ℚ) : entropy1 p T = rawEntropy1 p T := by
  rw [entropy1, rawEntropy1, ← polyEval_cast]
  push_cast
  rfl

/-- Lower bound of the steam entropy, with `k` and `n` for `Core.LogBounds`. -/
def entropy2Lo (p T : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  polyEvalQ (coeffsS2 T) p - gasConstant * LogBounds.hi p k n

/-- Upper bound of the steam entropy. -/
def entropy2Hi (p T : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  polyEvalQ (coeffsS2 T) p - gasConstant * LogBounds.lo p k n

/-- **Exact bounds of the steam entropy** at a rational point. -/
theorem entropy2_mem {p T : ℚ} {k : ℤ} (h : LogBounds.Ok p k) (n : ℕ) :
    (entropy2Lo p T k n : ℝ) ≤ entropy2 p T ∧ entropy2 p T ≤ entropy2Hi p T k n := by
  have hl := LogBounds.mem h n
  have hR : (0 : ℝ) ≤ (gasConstant : ℚ) := by rw [gasConstant]; norm_num
  rw [entropy2, entropy2Lo, entropy2Hi, polyEval_cast]
  push_cast
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl.2 hR]
  · nlinarith [mul_le_mul_of_nonneg_left hl.1 hR]

/-! ### Wet steam -/

/-- **Entropy of boiling water** at `T`. -/
noncomputable def satLiquidEntropy (T : ℚ) : ℝ := entropy1 (satPressure T) T

/-- **Entropy of dry steam** at `T`. -/
noncomputable def satVaporEntropy (T : ℚ) : ℝ := entropy2 (satPressure T) T

/-- **Entropy of wet steam** at `T` with the dryness `x`. -/
noncomputable def wetEntropy (T x : ℚ) : ℝ := (1 - x) * satLiquidEntropy T + x * satVaporEntropy T

namespace Wet

/-- Lower bound of the wet steam entropy, given the bounds of `Box` and the logarithm hints `k1`
(for `pc - w`) and `k2` (for `pc + w`). -/
def entropyLo (T x pc w : ℚ) (k2 : ℤ) (n : ℕ) : ℚ :=
  (1 - x) * (polyEvalQ (coeffsS1 T) (a1 pc) - polyLip (coeffsS1 T) (|a1 pc| + w1 w) * w1 w) +
    x * (polyEvalQ (coeffsS2 T) pc - polyLip (coeffsS2 T) (|pc| + w) * w -
      gasConstant * LogBounds.hi (pc + w) k2 n)

/-- Upper bound of the wet steam entropy. -/
def entropyHi (T x pc w : ℚ) (k1 : ℤ) (n : ℕ) : ℚ :=
  (1 - x) * (polyEvalQ (coeffsS1 T) (a1 pc) + polyLip (coeffsS1 T) (|a1 pc| + w1 w) * w1 w) +
    x * (polyEvalQ (coeffsS2 T) pc + polyLip (coeffsS2 T) (|pc| + w) * w -
      gasConstant * LogBounds.lo (pc - w) k1 n)

/-- **Exact bounds of the wet steam entropy.** -/
theorem wetEntropy_mem {T x lo hi pc w : ℚ} {k1 k2 : ℤ} (h : Box T x lo hi pc w)
    (h1 : LogBounds.Ok (pc - w) k1) (h2 : LogBounds.Ok (pc + w) k2) (n : ℕ) :
    (entropyLo T x pc w k2 n : ℝ) ≤ wetEntropy T x ∧ wetEntropy T x ≤ entropyHi T x pc w k1 n := by
  have hp := abs_le.mp h.pressure
  have hw : (0 : ℝ) ≤ w := by exact_mod_cast h.2.2.2.2.2.1
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h.2.2.2.2.2.2.2.2.1
  have hx1 : (x : ℝ) ≤ 1 := by exact_mod_cast h.2.2.2.2.2.2.2.2.2
  have hR : (0 : ℝ) ≤ (gasConstant : ℚ) := by rw [gasConstant]; norm_num
  -- liquid part, as in `Box.abs_sub_le`
  set A : ℝ := 71 / 10 - satPressure T / (1653 / 100)
  have hA : |A - (a1 pc : ℚ)| ≤ (w1 w : ℚ) := by
    have e : A - (a1 pc : ℚ) = -((satPressure T - pc) / (1653 / 100)) := by
      simp only [A, a1]
      push_cast
      ring
    rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1653 / 100), w1]
    push_cast
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)
  have hM1a : |A| ≤ ((|a1 pc| + w1 w : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_abs_le_abs_sub A (a1 pc : ℝ)
    linarith
  have hM1b : |((a1 pc : ℚ) : ℝ)| ≤ ((|a1 pc| + w1 w : ℚ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ (w1 w : ℚ) := by rw [w1]; push_cast; positivity
    linarith
  have L1 := polyEval_sub (coeffsS1 T) hM1a hM1b
  have L1n : (0 : ℝ) ≤ (polyLip (coeffsS1 T) (|a1 pc| + w1 w) : ℚ) := by
    exact_mod_cast polyLip_nonneg _
      (add_nonneg (abs_nonneg _) (div_nonneg h.2.2.2.2.2.1 (by norm_num)))
  have E1 := abs_le.mp (L1.trans (mul_le_mul_of_nonneg_left hA L1n))
  -- steam part
  have hM2a : |satPressure T| ≤ ((|pc| + w : ℚ) : ℝ) := by
    push_cast
    have := abs_sub_abs_le_abs_sub (satPressure T) (pc : ℝ)
    have := h.pressure
    linarith
  have hM2b : |((pc : ℚ) : ℝ)| ≤ ((|pc| + w : ℚ) : ℝ) := by
    push_cast
    linarith
  have L2 := polyEval_sub (coeffsS2 T) hM2a hM2b
  have L2n : (0 : ℝ) ≤ (polyLip (coeffsS2 T) (|pc| + w) : ℚ) := by
    exact_mod_cast polyLip_nonneg _ (add_nonneg (abs_nonneg _) h.2.2.2.2.2.1)
  have E2 := abs_le.mp (L2.trans (mul_le_mul_of_nonneg_left h.pressure L2n))
  -- logarithm of the saturation pressure
  have b1 := LogBounds.mem h1 n
  have b2 := LogBounds.mem h2 n
  have q1 : (0 : ℝ) < ((pc - w : ℚ) : ℝ) := by exact_mod_cast h1.1
  push_cast at q1 b1 b2
  have l1 : Real.log ((pc : ℝ) - w) ≤ Real.log (satPressure T) :=
    Real.log_le_log q1 (by linarith)
  have l2 : Real.log (satPressure T) ≤ Real.log ((pc : ℝ) + w) :=
    Real.log_le_log (by linarith) (by linarith)
  have g1 := mul_le_mul_of_nonneg_left (b1.1.trans l1) hR
  have g2 := mul_le_mul_of_nonneg_left (l2.trans b2.2) hR
  rw [polyEval_cast] at E1 E2
  rw [wetEntropy, satLiquidEntropy, satVaporEntropy, entropy1, entropy2, entropyLo, entropyHi]
  push_cast
  generalize polyEval (coeffsS1 T) A = P1 at *
  generalize polyEval (coeffsS2 T) (satPressure T) = P2 at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left E1.1 (by linarith : (0 : ℝ) ≤ 1 - x),
    mul_le_mul_of_nonneg_left E1.2 (by linarith : (0 : ℝ) ≤ 1 - x),
    mul_le_mul_of_nonneg_left E2.1 hx0, mul_le_mul_of_nonneg_left E2.2 hx0,
    mul_le_mul_of_nonneg_left g1 hx0, mul_le_mul_of_nonneg_left g2 hx0]

end Wet

end IF97

namespace SteamBalance

open IF97

/-- **Second law for a dry turbine**, exact check: the outlet entropy (lower bound) is at least the
inlet entropy (upper bound). `k` are the hints of `Core.LogBounds`, `n` the number of terms. -/
def Turbine.SecondLaw (U : Turbine) (ki ko : ℤ) (n : ℕ) : Prop :=
  LogBounds.Ok U.inPressure ki ∧ LogBounds.Ok U.outPressure ko ∧
    entropy2Hi U.inPressure U.inTemperature ki n ≤ entropy2Lo U.outPressure U.outTemperature ko n

instance (U : Turbine) (ki ko : ℤ) (n : ℕ) : Decidable (U.SecondLaw ki ko n) := by
  unfold Turbine.SecondLaw; infer_instance

/-- **The entropy does not fall** through the turbine. -/
theorem Turbine.SecondLaw.le {U : Turbine} {ki ko : ℤ} {n : ℕ} (h : U.SecondLaw ki ko n) :
    entropy2 U.inPressure U.inTemperature ≤ entropy2 U.outPressure U.outTemperature := by
  have a := (entropy2_mem (T := U.inTemperature) h.1 n).2
  have b := (entropy2_mem (T := U.outTemperature) h.2.1 n).1
  have c : ((entropy2Hi U.inPressure U.inTemperature ki n : ℚ) : ℝ) ≤
      entropy2Lo U.outPressure U.outTemperature ko n := by exact_mod_cast h.2.2
  linarith

/-- **Second law for a turbine with a wet outlet**, exact check. -/
def WetTurbine.SecondLaw (U : WetTurbine) (lo hi pc w : ℚ) (ki k1 k2 : ℤ) (n : ℕ) : Prop :=
  Wet.Box U.outTemperature U.outDryness lo hi pc w ∧ LogBounds.Ok U.inPressure ki ∧
    LogBounds.Ok (pc - w) k1 ∧ LogBounds.Ok (pc + w) k2 ∧
    entropy2Hi U.inPressure U.inTemperature ki n ≤
      Wet.entropyLo U.outTemperature U.outDryness pc w k2 n

instance (U : WetTurbine) (lo hi pc w : ℚ) (ki k1 k2 : ℤ) (n : ℕ) :
    Decidable (U.SecondLaw lo hi pc w ki k1 k2 n) := by
  unfold WetTurbine.SecondLaw; infer_instance

/-- **The entropy does not fall** through the turbine. -/
theorem WetTurbine.SecondLaw.le {U : WetTurbine} {lo hi pc w : ℚ} {ki k1 k2 : ℤ} {n : ℕ}
    (h : U.SecondLaw lo hi pc w ki k1 k2 n) :
    entropy2 U.inPressure U.inTemperature ≤ wetEntropy U.outTemperature U.outDryness := by
  have a := (entropy2_mem (T := U.inTemperature) h.2.1 n).2
  have b := (Wet.wetEntropy_mem h.1 h.2.2.1 h.2.2.2.1 n).1
  have c : ((entropy2Hi U.inPressure U.inTemperature ki n : ℚ) : ℝ) ≤
      Wet.entropyLo U.outTemperature U.outDryness pc w k2 n := by exact_mod_cast h.2.2.2.2
  linarith

end SteamBalance

end Englib
