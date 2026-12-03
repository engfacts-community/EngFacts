/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow in pipes

## Main definitions

* `Fluid.IsLaminar`: velocity in a round pipe with smooth, slow (laminar) flow.
* `Fluid.reynolds`: the Reynolds number.

## Main statements

* `Fluid.IsLaminar.eq`: the velocity profile is a parabola.
* `Fluid.IsLaminar.flow`: **Hagen-Poiseuille**, the flow is `π G R⁴ / (8 μ)`.
* `Fluid.darcy_laminar`: the friction factor is `64 / Re`.
* `Fluid.loss_series`, `loss_parallel`: pipes one after the other, and side by side.

## Implementation notes

Steady flow far from the ends, Newtonian fluid, constant properties. Laminar flow itself is a
hypothesis: the Reynolds number below which it holds is an experimental fact, not given here.

## Tags

pipe, laminar flow, Hagen-Poiseuille, Reynolds number, head loss
-/

namespace Englib

namespace Fluid

open Real

/-- Velocity `u` at the distance `r` from the axis of a pipe of radius `R`, for a viscosity `μ`
and a pressure drop `G` per unit length. The derivative is the balance of forces on a
cylinder of fluid. -/
structure IsLaminar (G μ R : ℝ) (u : ℝ → ℝ) : Prop where
  /-- Pressure and viscous stress balance. -/
  balance : ∀ r, HasDerivAt u (-(G * r / (2 * μ))) r
  /-- The fluid sticks to the wall. -/
  wall : u R = 0

variable {G μ R : ℝ} {u : ℝ → ℝ}

/-- The profile is a parabola. -/
theorem IsLaminar.eq (h : IsLaminar G μ R u) (r : ℝ) :
    u r = G * (R ^ 2 - r ^ 2) / (4 * μ) := by
  have hd : ∀ x, HasDerivAt (fun x => u x + G / (4 * μ) * x ^ 2) 0 x := fun x =>
    ((h.balance x).add ((hasDerivAt_pow 2 x).const_mul (G / (4 * μ)))).congr_deriv (by
      push_cast
      ring)
  have e := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) r R
  have e' : u r + G / (4 * μ) * r ^ 2 = u R + G / (4 * μ) * R ^ 2 := e
  rw [h.wall] at e'
  linear_combination e'

/-- Such a flow exists. -/
theorem isLaminar_parabola (G μ R : ℝ) :
    IsLaminar G μ R (fun r => G / (4 * μ) * (R ^ 2 - r ^ 2)) := by
  refine ⟨fun r => ?_, by simp⟩
  exact (((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (G / (4 * μ))).congr_deriv (by
    push_cast
    ring)

/-- **Hagen-Poiseuille**: the flow through the section. -/
theorem IsLaminar.flow (h : IsLaminar G μ R u) :
    ∫ r in (0 : ℝ)..R, 2 * π * r * u r = π * G * R ^ 4 / (8 * μ) := by
  have e : ∀ r, 2 * π * r * u r =
      π * G * R ^ 2 / (2 * μ) * r ^ 1 - π * G / (2 * μ) * r ^ 3 := fun r => by
    rw [h.eq r]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  push_cast
  ring

/-- Reynolds number: density, mean velocity, diameter, viscosity. -/
noncomputable def reynolds (ρ V D μ : ℝ) : ℝ := ρ * V * D / μ

/-- **Friction factor of laminar flow**: the pressure drop of Hagen-Poiseuille at the mean
velocity `V` is the Darcy formula with `f = 64 / Re`. -/
theorem darcy_laminar {ρ V D μ G : ℝ} (hρ : 0 < ρ) (hV : 0 < V) (hD : 0 < D) (hμ : 0 < μ)
    (h : π * (D / 2) ^ 2 * V = π * G * (D / 2) ^ 4 / (8 * μ)) :
    G = 64 / reynolds ρ V D μ * (ρ * V ^ 2 / (2 * D)) := by
  have hp := pi_pos
  have hV0 := hV.ne'
  have h' : 32 * μ * V = G * D ^ 2 := by
    field_simp at h
    linarith
  unfold reynolds
  field_simp
  linarith

/-- Pipes one after the other: the resistances add. -/
theorem loss_series (r₁ r₂ Q : ℝ) : r₁ * Q ^ 2 + r₂ * Q ^ 2 = (r₁ + r₂) * Q ^ 2 := by ring

/-- **Pipes side by side**, with the same head loss: write each resistance as `1 / a²`; the
numbers `a` add. -/
theorem loss_parallel {a₁ a₂ Q₁ Q₂ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (q1 : 0 ≤ Q₁) (q2 : 0 ≤ Q₂)
    (h : 1 / a₁ ^ 2 * Q₁ ^ 2 = 1 / a₂ ^ 2 * Q₂ ^ 2) :
    1 / a₁ ^ 2 * Q₁ ^ 2 = 1 / (a₁ + a₂) ^ 2 * (Q₁ + Q₂) ^ 2 := by
  have e : ∀ a Q : ℝ, 1 / a ^ 2 * Q ^ 2 = (Q / a) ^ 2 := fun a Q => by ring
  rw [e, e] at h
  have h' : Q₁ / a₁ = Q₂ / a₂ :=
    (pow_left_inj₀ (div_nonneg q1 h1.le) (div_nonneg q2 h2.le) two_ne_zero).mp h
  have hs : a₁ + a₂ ≠ 0 := by positivity
  rw [e, e]
  congr 1
  rw [div_eq_div_iff h1.ne' h2.ne'] at h'
  rw [div_eq_div_iff h1.ne' hs]
  linarith

end Fluid

end Englib
