/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Attenuation through layers

## Main definitions

* `Nuclear.transmitted`: flux behind layers, with a build-up factor.

## Main statements

* `Nuclear.transmitted_le`: a thickness test that meets a target.

## Implementation notes

One energy, narrow beam, multiplied by a build-up factor `B ≥ 1` for the
scattered part. `B` depends on the layers and energy: it is a parameter, and
**`B = 1` is not on the safe side**.

## Tags

nuclear engineering, shielding, attenuation, build-up factor
-/

namespace EngFacts

namespace Nuclear

variable {ι : Type} [Fintype ι]

/-- Flux behind layers with coefficients `μ` and thicknesses `x`. -/
noncomputable def transmitted (I₀ B : ℝ) (μ x : ι → ℝ) : ℝ :=
  I₀ * B * Real.exp (-∑ i, μ i * x i)

/-- Order of the layers does not matter in this model. -/
theorem transmitted_equiv (I₀ B : ℝ) (μ x : ι → ℝ) (e : ι ≃ ι) :
    transmitted I₀ B (μ ∘ e) (x ∘ e) = transmitted I₀ B μ x := by
  simp only [transmitted, Function.comp]
  rw [Equiv.sum_comp e fun i => μ i * x i]

/-- **Enough optical thickness meets the target** `I₁`. -/
theorem transmitted_le {I₀ B I₁ : ℝ} {μ x : ι → ℝ} (hI : 0 < I₀) (hB : 0 < B) (h1 : 0 < I₁)
    (h : Real.log (I₀ * B / I₁) ≤ ∑ i, μ i * x i) : transmitted I₀ B μ x ≤ I₁ := by
  have hp : 0 < I₀ * B := mul_pos hI hB
  have h2 := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos hp h1), div_le_iff₀ h1] at h2
  rw [transmitted, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

end Nuclear

end EngFacts
