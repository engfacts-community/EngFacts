/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow in thin tubes (Hagen–Poiseuille)

Slow (laminar) flow in a round tube: hydraulic resistance `R = 8 μ L / (π r⁴)`, flow `Q = Δp / R`.

## Main definitions

* `Microchannel.resistance`, `Microchannel.flow`.

## Main statements

* `Microchannel.resistance_half`: **half the radius, sixteen times the resistance**.
* `Microchannel.flow_series_le`: a second tube in series always lowers the flow.

## Implementation notes

Laminar, fully developed flow, Newtonian fluid, rigid tube.

## Tags

Hagen–Poiseuille, microfluidics, hydraulic resistance, laminar flow
-/

namespace Englib

namespace Microchannel

/-- Hydraulic resistance (Pa s/m³): viscosity `μ` (Pa s), length `L` (m), radius `r` (m). -/
noncomputable def resistance (μ L r : ℝ) : ℝ := 8 * μ * L / (Real.pi * r ^ 4)

/-- Flow (m³/s) through a resistance `R` for a pressure difference `Δp` (Pa). -/
noncomputable def flow (Δp R : ℝ) : ℝ := Δp / R

/-- **Half the radius, sixteen times the resistance.** -/
theorem resistance_half (μ L r : ℝ) : resistance μ L (r / 2) = 16 * resistance μ L r := by
  unfold resistance
  rw [div_pow]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- A second tube in series always lowers the flow. -/
theorem flow_series_le {Δp R₁ R₂ : ℝ} (hp : 0 ≤ Δp) (h1 : 0 < R₁) (h2 : 0 ≤ R₂) :
    flow Δp (R₁ + R₂) ≤ flow Δp R₁ :=
  div_le_div_of_nonneg_left hp h1 (by linarith)

end Microchannel

end Englib
