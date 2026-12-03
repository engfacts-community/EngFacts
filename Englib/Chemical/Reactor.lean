/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chemical reactors, first order reaction

## Main definitions

* `Reactor.stirred`: outlet of a stirred tank; `Reactor.tanks`: of `n` equal tanks in a row.
* `Reactor.IsPlug`: concentration along a tube (plug flow).

## Main statements

* `Reactor.stirred_balance`: what enters is what leaves and what reacts.
* `Reactor.IsPlug.eq`: exponential decrease in the tube.
* `Reactor.plug_le_tanks`, `tanks_le_stirred`: **for the same volume, a tube converts at least as
  much as tanks in a row, and these at least as much as one tank**.

## Implementation notes

Steady state, constant temperature and density, perfect mixing (tank) or none (tube). One first
order reaction; other orders can reverse the comparison.

## Tags

reactor, stirred tank, plug flow, conversion
-/

namespace Englib

namespace Reactor

/-- Outlet concentration of a stirred tank: inlet `c₀`, rate constant `k`, residence time `τ`. -/
noncomputable def stirred (c₀ k τ : ℝ) : ℝ := c₀ / (1 + k * τ)

/-- `n` equal tanks in a row, with the total residence time `τ`. -/
noncomputable def tanks (n : ℕ) (c₀ k τ : ℝ) : ℝ := c₀ / (1 + k * τ / n) ^ n

/-- Concentration along a tube, as a function of the residence time. -/
def IsPlug (k : ℝ) (c : ℝ → ℝ) : Prop := ∀ t, HasDerivAt c (-(k * c t)) t

/-- What enters is what leaves and what reacts. -/
theorem stirred_balance {c₀ k τ : ℝ} (h : 1 + k * τ ≠ 0) :
    c₀ = stirred c₀ k τ + k * stirred c₀ k τ * τ := by
  unfold stirred
  field_simp

/-- Exponential decrease. -/
theorem IsPlug.eq {k : ℝ} {c : ℝ → ℝ} (h : IsPlug k c) (t : ℝ) :
    c t = c 0 * Real.exp (-(k * t)) := by
  have hl : ∀ t, HasDerivAt (fun t => k * t) k t := fun t => by
    simpa using (hasDerivAt_id t).const_mul k
  have hd : ∀ t, HasDerivAt (fun t => c t * Real.exp (k * t)) 0 t := fun t =>
    ((h t).mul (hl t).exp).congr_deriv (by ring)
  have e : c t * Real.exp (k * t) = c 0 * Real.exp (k * 0) :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  rw [mul_zero, Real.exp_zero, mul_one] at e
  rw [← e, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

variable {c₀ k τ : ℝ}

/-- **A tube converts at least as much as tanks in a row.** -/
theorem plug_le_tanks (h0 : 0 ≤ c₀) (hk : 0 ≤ k * τ) {n : ℕ} (hn : 0 < n) :
    c₀ * Real.exp (-(k * τ)) ≤ tanks n c₀ k τ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (1 + k * τ / n) ^ n := by positivity
  have h1 : (1 + k * τ / n) ^ n ≤ Real.exp (k * τ) := by
    have := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (k * τ / n)) n
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne'] at this
    rwa [add_comm]
  unfold tanks
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left h0 hp h1

/-- **Tanks in a row convert at least as much as one tank.** -/
theorem tanks_le_stirred (h0 : 0 ≤ c₀) (hk : 0 ≤ k * τ) {n : ℕ} (hn : 0 < n) :
    tanks n c₀ k τ ≤ stirred c₀ k τ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + k * τ ≤ (1 + k * τ / n) ^ n := by
    have hx : (0 : ℝ) ≤ k * τ / n := by positivity
    have := one_add_mul_le_pow (a := k * τ / n) (by linarith) n
    rwa [mul_div_cancel₀ _ hn'.ne'] at this
  exact div_le_div_of_nonneg_left h0 (by positivity) h1

end Reactor

end Englib
