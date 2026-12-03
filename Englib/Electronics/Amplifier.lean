/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplifiers with feedback

## Main definitions

* `Amplifier.IsAmplifier`: operational amplifier and two resistors.
* `Amplifier.Design`, `Amplifier.Design.Check`: exact check.

## Main statements

* `Amplifier.IsAmplifier.gain`: gain of the whole circuit.
* `Amplifier.Design.mem`: **the gain is within its limits** for every part within its tolerance.

## Implementation notes

Steady, no input current, output far from its limits. Frequency and noise are not checked.

## Tags

operational amplifier, feedback, gain
-/

namespace Englib

namespace Amplifier

/-- Amplifier of gain `a`: input `v`, output `u`, resistance `r` from the feedback point to ground
and `s` from the output to it. -/
structure IsAmplifier {K : Type} [Field K] (a r s v u : K) : Prop where
  /-- The output is `a` times the difference of the inputs. -/
  output : u = a * (v - u * r / (r + s))

/-- **Gain of the circuit**: `u / v = 1 / (1/a + r/(r+s))`. -/
theorem IsAmplifier.gain {K : Type} [Field K] {a r s v u : K} (h : IsAmplifier a r s v u)
    (ha : a ≠ 0) : u * (1 / a + r / (r + s)) = v := by
  have e := h.output
  have : u * (1 / a) = v - u * r / (r + s) := by
    rw [mul_one_div, div_eq_iff ha, mul_comm]
    exact e
  rw [mul_add, this]
  ring

/-- Amplifier to check. -/
structure Design where
  /-- Smallest gain of the amplifier alone. -/
  alone : ℚ
  /-- Smallest resistance to ground. -/
  rLow : ℚ
  /-- Largest resistance to ground. -/
  rHigh : ℚ
  /-- Smallest feedback resistance. -/
  sLow : ℚ
  /-- Largest feedback resistance. -/
  sHigh : ℚ
  /-- Smallest allowed gain of the circuit. -/
  low : ℚ
  /-- Largest allowed gain of the circuit. -/
  high : ℚ

namespace Design

variable (c : Design)

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 < c.alone ∧ 0 < c.rLow ∧ c.rLow ≤ c.rHigh ∧ 0 < c.sLow ∧ c.sLow ≤ c.sHigh ∧ 0 < c.low ∧
    0 < c.high

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- Inverse of the lowest gain. -/
def worstLow : ℚ := 1 / c.alone + c.rHigh / (c.rHigh + c.sLow)

/-- Inverse of the highest gain. -/
def worstHigh : ℚ := c.rLow / (c.rLow + c.sHigh)

/-- **Exact check.** -/
def Check : Prop := c.Sound ∧ c.low * c.worstLow ≤ 1 ∧ 1 ≤ c.high * c.worstHigh

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The gain is within its limits** for all parts within their tolerances, for a positive
input. -/
theorem mem (h : c.Check) {a r s v u : ℝ} (hA : (c.alone : ℝ) ≤ a) (hr : (c.rLow : ℝ) ≤ r)
    (hr' : r ≤ c.rHigh) (hs : (c.sLow : ℝ) ≤ s) (hs' : s ≤ c.sHigh) (hv : 0 < v)
    (hu : IsAmplifier a r s v u) : c.low * v ≤ u ∧ u ≤ c.high * v := by
  obtain ⟨⟨o, r0, -, s0, -, l0, h0⟩, h1, h2⟩ := h
  have o' : (0 : ℝ) < c.alone := by exact_mod_cast o
  have r0' : (0 : ℝ) < c.rLow := by exact_mod_cast r0
  have s0' : (0 : ℝ) < c.sLow := by exact_mod_cast s0
  have l0' : (0 : ℝ) < c.low := by exact_mod_cast l0
  have h0' : (0 : ℝ) < c.high := by exact_mod_cast h0
  have h1' : (c.low : ℝ) * (1 / c.alone + c.rHigh / (c.rHigh + c.sLow)) ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    simpa [worstLow] using this
  have h2' : 1 ≤ (c.high : ℝ) * (c.rLow / (c.rLow + c.sHigh)) := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    simpa [worstHigh] using this
  have hapos := o'.trans_le hA
  have hrpos := r0'.trans_le hr
  have hspos := s0'.trans_le hs
  have hg := hu.gain hapos.ne'
  set k := 1 / a + r / (r + s) with hk
  have kpos : 0 < k := by positivity
  have upos : 0 < u := by
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hn)) kpos.le]
  have k1 : k ≤ 1 / c.alone + c.rHigh / (c.rHigh + c.sLow) := by
    have a1 := one_div_le_one_div_of_le o' hA
    have a2 : r / (r + s) ≤ c.rHigh / (c.rHigh + c.sLow) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_le_mul hr' hs s0'.le (hrpos.le.trans hr')]
    linarith
  have k2 : (c.rLow : ℝ) / (c.rLow + c.sHigh) ≤ k := by
    have a1 : 0 < 1 / a := by positivity
    have a2 : (c.rLow : ℝ) / (c.rLow + c.sHigh) ≤ r / (r + s) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_le_mul hr hs' hspos.le hrpos.le]
    linarith
  have m1 : (c.low : ℝ) * k ≤ 1 := (mul_le_mul_of_nonneg_left k1 l0'.le).trans h1'
  have m2 : 1 ≤ (c.high : ℝ) * k := h2'.trans (mul_le_mul_of_nonneg_left k2 h0'.le)
  rw [← hg]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left m1 upos.le]
  · nlinarith [mul_le_mul_of_nonneg_left m2 upos.le]

end Design

end Amplifier

end Englib
