/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radioactive decay and decay heat

## Main definitions

* `Nuclear.DecayHeat`: decay heat after shutdown, a sum of exponentials.

## Main statements

* `Nuclear.hasDerivAt_decay`: `N₀ e^(−λt)` solves `N' = −λ N`.
* `Nuclear.DecayHeat.power_antitone`: decay heat never rises after shutdown.
* `Nuclear.DecayHeat.power_le`: it falls at least like its slowest term.
* `Nuclear.DecayHeat.cooled_after`: cooling that suffices once suffices later.

## Implementation notes

No standard coefficients are built in: `a_i` and `λ_i` are parameters, to be
taken from a named standard by the user. Fission after shutdown is not included.

## Tags

nuclear engineering, radioactive decay, decay heat, residual heat removal
-/

namespace EngFacts

namespace Nuclear

/-- The decay law solves `N' = −λ N`. -/
theorem hasDerivAt_decay (N₀ l t : ℝ) :
    HasDerivAt (fun t => N₀ * Real.exp (-l * t)) (-l * (N₀ * Real.exp (-l * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-l)).exp).const_mul N₀
  convert h using 1
  ring

/-- Decay heat `Σ a_i e^(−λ_i t)`, `t` being the time after shutdown. -/
structure DecayHeat (ι : Type) where
  /-- Power of each term at shutdown. -/
  a : ι → ℝ
  /-- Decay constant of each term. -/
  decay : ι → ℝ
  /-- Powers are not negative. -/
  a_nonneg : ∀ i, 0 ≤ a i
  /-- Every term decays. -/
  decay_pos : ∀ i, 0 < decay i

namespace DecayHeat

variable {ι : Type} [Fintype ι] (D : DecayHeat ι)

/-- Decay heat at time `t`. -/
noncomputable def power (t : ℝ) : ℝ := ∑ i, D.a i * Real.exp (-D.decay i * t)

/-- Decay heat is not negative. -/
theorem power_nonneg (t : ℝ) : 0 ≤ D.power t :=
  Finset.sum_nonneg fun i _ => mul_nonneg (D.a_nonneg i) (Real.exp_pos _).le

/-- **Decay heat never rises.** -/
theorem power_antitone : Antitone D.power := fun s t h =>
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [D.decay_pos i])) (D.a_nonneg i)

/-- Decay heat falls at least like `e^(−l t)`, for `l` below every constant. -/
theorem power_le {l t : ℝ} (hl : ∀ i, l ≤ D.decay i) (ht : 0 ≤ t) :
    D.power t ≤ D.power 0 * Real.exp (-l * t) := by
  simp only [power, mul_zero, Real.exp_zero, mul_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [hl i])) (D.a_nonneg i)

/-- **Cooling that removes the decay heat at time `s` removes it ever after.** -/
theorem cooled_after {Q s t : ℝ} (h : D.power s ≤ Q) (hst : s ≤ t) : D.power t ≤ Q :=
  (D.power_antitone hst).trans h

end DecayHeat

end Nuclear

end EngFacts
