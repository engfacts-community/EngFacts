/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coil springs

## Main definitions

* `Spring.shear`: largest stress in the wire; `Spring.Design`, `Spring.Design.Check`.

## Main statements

* `Spring.series`, `parallel`: springs together.
* `Spring.energy`: energy stored.
* `Spring.Design.ok`: **stress allowed, and the coils do not touch**.

## Implementation notes

Round wire, steady load. The correction factor for the curved wire is an input. Buckling of the
spring and repeated loads are not checked.

## Tags

spring, shear stress, stiffness
-/

namespace Englib

namespace Spring

/-- Springs in series: the stretches add. -/
theorem series {K : Type} [Field K] {F a b x y : K} (ha : a ≠ 0) (hb : b ≠ 0) (hx : F = a * x)
    (hy : F = b * y) : x + y = F * (1 / a + 1 / b) := by
  have e : F * (1 / a + 1 / b) = F / a + F / b := by ring
  rw [e]
  nth_rewrite 1 [hx]
  rw [hy, mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb]

/-- Springs side by side: the forces add. -/
theorem parallel {K : Type} [Field K] {F G a b x : K} (hF : F = a * x) (hG : G = b * x) :
    F + G = (a + b) * x := by
  rw [hF, hG]
  ring

/-- Energy stored: half of force times stretch. -/
theorem energy (k x : ℝ) : ∫ t in (0 : ℝ)..x, k * t = k * x * x / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Largest shear stress: force `F`, coil diameter `D`, wire diameter `d`, correction `w`. -/
noncomputable def shear (F D d w : ℝ) : ℝ := w * (8 * F * D) / (Real.pi * d ^ 3)

/-- Coil spring to check. -/
structure Design where
  /-- Largest force. -/
  force : ℚ
  /-- Diameter of the coil (middle of the wire). -/
  coil : ℚ
  /-- Diameter of the wire. -/
  wire : ℚ
  /-- Number of active turns. -/
  turns : ℚ
  /-- Shear modulus. -/
  modulus : ℚ
  /-- Correction for the curved wire, at least 1. -/
  correction : ℚ
  /-- Allowed shear stress. -/
  allowed : ℚ
  /-- Room between the coils: largest change of length. -/
  room : ℚ

/-- A number below `π`: the first decimals, cut. -/
def piLow : ℚ := 314 / 100

/-- It is below `π`. -/
theorem piLow_lt : (piLow : ℝ) < Real.pi := by
  have := Real.pi_gt_d2
  norm_num [piLow] at *
  linarith

namespace Design

variable (c : Design)

/-- Stress, rounded up. -/
def stress : ℚ := c.correction * (8 * c.force * c.coil) / (piLow * c.wire ^ 3)

/-- Change of length. -/
def stretch : ℚ := 8 * c.force * c.coil ^ 3 * c.turns / (c.modulus * c.wire ^ 4)

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 ≤ c.force ∧ 0 < c.wire ∧ c.wire < c.coil ∧ 0 < c.turns ∧ 0 < c.modulus ∧ 1 ≤ c.correction

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop := c.Sound ∧ c.stress ≤ c.allowed ∧ c.stretch ≤ c.room

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The stress is allowed and the coils do not touch**, for every force up to the largest. -/
theorem ok (h : c.Check) {F : ℝ} (h0 : 0 ≤ F) (hF : F ≤ c.force) :
    shear F c.coil c.wire c.correction ≤ c.allowed ∧
      8 * F * (c.coil : ℝ) ^ 3 * c.turns / (c.modulus * (c.wire : ℝ) ^ 4) ≤ c.room := by
  obtain ⟨⟨-, w0, wc, t0, m0, k1⟩, hs, hr⟩ := h
  have w0' : (0 : ℝ) < c.wire := by exact_mod_cast w0
  have c0' : (0 : ℝ) < c.coil := by exact_mod_cast w0.trans wc
  have t0' : (0 : ℝ) < c.turns := by exact_mod_cast t0
  have m0' : (0 : ℝ) < c.modulus := by exact_mod_cast m0
  have k0' : (0 : ℝ) < c.correction := by exact_mod_cast zero_lt_one.trans_le k1
  have p0 : (0 : ℝ) < piLow := by norm_num [piLow]
  have hs' : (c.correction : ℝ) * (8 * c.force * c.coil) / (piLow * (c.wire : ℝ) ^ 3) ≤
      c.allowed := by
    have := (Rat.cast_le (K := ℝ)).mpr hs
    simpa [stress] using this
  have hr' : 8 * (c.force : ℝ) * (c.coil : ℝ) ^ 3 * c.turns / (c.modulus * (c.wire : ℝ) ^ 4) ≤
      c.room := by
    have := (Rat.cast_le (K := ℝ)).mpr hr
    simpa [stretch] using this
  constructor
  · refine le_trans ?_ hs'
    unfold shear
    have hF0 := h0.trans hF
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · gcongr
    · exact mul_le_mul_of_nonneg_right piLow_lt.le (by positivity)
  · refine le_trans ?_ hr'
    gcongr

end Design

end Spring

end Englib
