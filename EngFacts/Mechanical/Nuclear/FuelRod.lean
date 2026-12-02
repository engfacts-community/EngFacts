/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Validity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Temperatures of a fuel rod and its coolant

## Main definitions

* `Nuclear.pelletTemp`: temperature in a pellet with uniform heat source.
* `Nuclear.outletTemp`: coolant temperature after it took the power `Q`.
* `Nuclear.DNBOK`: margin to the departure from nucleate boiling.
* `Nuclear.DNBValidated`: the same, refused outside the range of the correlation.

## Main statements

* `Nuclear.pellet_heat_balance`: through every radius flows the heat produced
  inside it.
* `Nuclear.pelletTemp_le_center`: the centre is the hottest point.
* `Nuclear.center_sub_surface`: the rise is `q' / (4πk)`; the radius drops out.
* `Nuclear.DNBOK.flux_lt`: a ratio above `1` keeps the flux below the critical one.

## Implementation notes

Steady state, constant conductivity, radial conduction only, constant heat
capacity of the coolant. The critical heat flux comes from a correlation
chosen by the user: its name and validity are evidence. Real `UO₂`
conductivity falls with temperature and burnup; use a lower bound.

## Tags

nuclear engineering, fuel rod, heat conduction, DNBR, thermal hydraulics
-/

namespace EngFacts

namespace Nuclear

/-- Temperature at radius `r` of a pellet of radius `R`, surface temperature
`Ts`, conductivity `k`, heat source `q` per volume. -/
noncomputable def pelletTemp (Ts q k R r : ℝ) : ℝ := Ts + q * (R ^ 2 - r ^ 2) / (4 * k)

/-- **Heat balance** per unit length: conduction through radius `r` carries
the heat produced inside it, `−k T'(r) 2πr = q π r²`. -/
theorem pellet_heat_balance {Ts q k R : ℝ} (hk : k ≠ 0) (r : ℝ) :
    HasDerivAt (pelletTemp Ts q k R) (-(q * r / (2 * k))) r ∧
      -k * (-(q * r / (2 * k))) * (2 * Real.pi * r) = q * (Real.pi * r ^ 2) := by
  constructor
  · have h := (((((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul q).div_const
      (4 * k)).const_add Ts)
    have e : -(q * r / (2 * k)) = q * -(((2 : ℕ) : ℝ) * r ^ (2 - 1)) / (4 * k) := by
      push_cast
      field_simp
      ring
    rw [e]
    exact h
  · field_simp

/-- The centre is the hottest point. -/
theorem pelletTemp_le_center {Ts q k R : ℝ} (hk : 0 < k) (hq : 0 ≤ q) (r : ℝ) :
    pelletTemp Ts q k R r ≤ pelletTemp Ts q k R 0 := by
  have h : q * (R ^ 2 - r ^ 2) / (4 * k) ≤ q * (R ^ 2 - 0 ^ 2) / (4 * k) := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hq) (by linarith)
    nlinarith [sq_nonneg r]
  exact add_le_add_right h Ts

/-- The rise from surface to centre is `q' / (4πk)`, with `q' = q π R²`. -/
theorem center_sub_surface (Ts q k R : ℝ) :
    pelletTemp Ts q k R 0 - pelletTemp Ts q k R R =
      q * (Real.pi * R ^ 2) / (4 * Real.pi * k) := by
  have := Real.pi_pos.ne'
  rcases eq_or_ne k 0 with rfl | hk
  · simp [pelletTemp]
  · simp only [pelletTemp]
    field_simp
    ring

/-- Coolant outlet temperature: mass flow `m`, heat capacity `c`. -/
noncomputable def outletTemp (Tin Q m c : ℝ) : ℝ := Tin + Q / (m * c)

/-- The coolant carries away exactly the power. -/
theorem outletTemp_balance {Tin Q m c : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) :
    m * c * (outletTemp Tin Q m c - Tin) = Q := by
  unfold outletTemp
  field_simp
  ring

/-- More flow, colder outlet. -/
theorem outletTemp_anti {Tin Q m m' c : ℝ} (hQ : 0 ≤ Q) (hm : 0 < m) (hc : 0 < c) (h : m ≤ m') :
    outletTemp Tin Q m' c ≤ outletTemp Tin Q m c := by
  unfold outletTemp
  gcongr

/-- At every elevation, critical flux ≥ `limit` × actual flux. -/
def DNBOK {Z : Type} (limit : ℝ) (critical actual : Z → ℝ) : Prop :=
  ∀ z, 0 < actual z ∧ limit * actual z ≤ critical z

/-- A limit above `1` keeps the flux strictly below the critical flux. -/
theorem DNBOK.flux_lt {Z : Type} {limit : ℝ} {critical actual : Z → ℝ}
    (h : DNBOK limit critical actual) (hl : 1 < limit) (z : Z) : actual z < critical z :=
  (lt_mul_of_one_lt_left (h z).1 hl).trans_le (h z).2

/-- A margin survives when the correlation is wrong by a factor `e`, if
`1 < limit * e`. -/
theorem DNBOK.flux_lt_of_error {Z : Type} {limit e : ℝ} {critical actual real : Z → ℝ}
    (h : DNBOK limit critical actual) (he : 0 < e) (hr : ∀ z, e * critical z ≤ real z)
    (hl : 1 < limit * e) (z : Z) : actual z < real z := by
  have h1 := mul_le_mul_of_nonneg_left (h z).2 he.le
  have h2 := lt_mul_of_one_lt_left (h z).1 hl
  linarith [hr z]

/-- **Boiling margin with a validated correlation**: every state must be in the
range of the correlation, or there is no proof. -/
def DNBValidated {X Z : Type} (m : ValidatedModel X) (limit : ℚ) (state : Z → X)
    (actual : Z → ℚ) : Prop :=
  ∀ z, m.Valid (state z) ∧ 0 < actual z ∧
    limit * actual z ≤ m.formula (state z) * (1 - m.error)

/-- The real critical flux exceeds the flux everywhere. -/
theorem DNBValidated.flux_lt {X Z : Type} {m : ValidatedModel X} {limit : ℚ} {state : Z → X}
    {actual : Z → ℚ} {real : X → ℚ} (h : DNBValidated m limit state actual)
    (hm : m.Correct real) (hl : 1 < limit) (z : Z) : actual z < real (state z) :=
  (lt_mul_of_one_lt_left (h z).2.1 hl).trans_le (m.le_of_le hm (h z).1 (h z).2.2)

/-- One state out of range and nothing is proved. -/
theorem not_dnbValidated {X Z : Type} {m : ValidatedModel X} {limit : ℚ} {state : Z → X}
    {actual : Z → ℚ} {z : Z} (hz : ¬ m.Valid (state z)) :
    ¬ DNBValidated m limit state actual := fun h => hz (h z).1

end Nuclear

end EngFacts
