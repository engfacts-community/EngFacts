/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-law fluids

Shear stress `τ = k γ̇ⁿ`. For `n < 1` the fluid is shear-thinning (paint, blood, polymer melts); for
`n > 1` shear-thickening; `n = 1` is an ordinary (Newtonian) fluid.

## Main definitions

* `PowerLaw.stress`: `k γ̇ⁿ`.
* `PowerLaw.apparent`: apparent viscosity `k γ̇ⁿ⁻¹`.

## Main statements

* `PowerLaw.apparent_mul`: apparent viscosity times shear rate gives the stress.
* `PowerLaw.apparent_anti`: **a shear-thinning fluid gets thinner when sheared faster**.
* `PowerLaw.apparent_newtonian`: with `n = 1` the viscosity is constant.

## Tags

non-Newtonian, power law, rheology, shear thinning
-/

namespace Englib

namespace PowerLaw

/-- Shear stress (Pa): consistency `k` (Pa sⁿ), index `n`, shear rate `γ` (1/s). -/
noncomputable def stress (k n γ : ℝ) : ℝ := k * γ ^ n

/-- Apparent viscosity (Pa s). -/
noncomputable def apparent (k n γ : ℝ) : ℝ := k * γ ^ (n - 1)

/-- Apparent viscosity times shear rate gives the stress. -/
theorem apparent_mul {k n γ : ℝ} (hγ : γ ≠ 0) : apparent k n γ * γ = stress k n γ := by
  unfold apparent stress
  rw [Real.rpow_sub_one hγ]
  field_simp

/-- **A shear-thinning fluid gets thinner when sheared faster.** -/
theorem apparent_anti {k n γ γ' : ℝ} (hk : 0 ≤ k) (hn : n ≤ 1) (hγ : 0 < γ) (h : γ ≤ γ') :
    apparent k n γ' ≤ apparent k n γ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hγ h (by linarith)) hk

/-- With `n = 1` the viscosity is constant. -/
theorem apparent_newtonian (k γ : ℝ) : apparent k 1 γ = k := by
  simp [apparent]

end PowerLaw

end Englib
