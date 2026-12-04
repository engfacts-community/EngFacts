/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plastics that creep and relax

Two simple models of polymers:

* Kelvin–Voigt (spring and damper side by side) under a constant stress `σ`: the strain creeps up
  to `σ / E`, as `σ / E (1 - e^(-t/τ))`.
* Maxwell (spring and damper in a row) held at a constant strain: the stress relaxes as
  `σ₀ e^(-t/τ)`.

## Main definitions

* `Viscoelastic.creep`, `Viscoelastic.relax`.

## Main statements

* `Viscoelastic.creep_le`: **the creep strain never exceeds `σ / E`**.
* `Viscoelastic.creep_mono`: it only grows.
* `Viscoelastic.relax_half`: **the stress halves every `τ log 2`**.

## Tags

viscoelasticity, creep, stress relaxation, polymers
-/

namespace Englib

namespace Viscoelastic

/-- Creep strain at time `t`: stress `σ`, modulus `E`, time constant `τ`. -/
noncomputable def creep (σ E τ t : ℝ) : ℝ := σ / E * (1 - Real.exp (-(t / τ)))

/-- Relaxed stress at time `t` from `σ₀`. -/
noncomputable def relax (σ₀ τ t : ℝ) : ℝ := σ₀ * Real.exp (-(t / τ))

/-- **The creep strain never exceeds `σ / E`.** -/
theorem creep_le {σ E τ t : ℝ} (h : 0 ≤ σ / E) : creep σ E τ t ≤ σ / E := by
  unfold creep
  nlinarith [Real.exp_pos (-(t / τ))]

/-- It only grows. -/
theorem creep_mono {σ E τ t t' : ℝ} (h : 0 ≤ σ / E) (hτ : 0 < τ) (ht : t ≤ t') :
    creep σ E τ t ≤ creep σ E τ t' := by
  unfold creep
  have : Real.exp (-(t' / τ)) ≤ Real.exp (-(t / τ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ht hτ.le))
  nlinarith

/-- **The stress halves every `τ log 2`.** -/
theorem relax_half {σ₀ τ t : ℝ} (hτ : τ ≠ 0) :
    relax σ₀ τ (t + τ * Real.log 2) = relax σ₀ τ t / 2 := by
  unfold relax
  have e : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [add_div, mul_div_cancel_left₀ _ hτ, neg_add, Real.exp_add, e]
  ring

end Viscoelastic

end Englib
