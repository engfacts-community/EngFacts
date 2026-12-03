/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Civil.Beam.Bending
import Englib.Civil.Beam.Section

/-!
# Exact check of a beam

## Main definitions

* `Beam.Support`: on two supports, or held at one end.
* `Beam.Design`; `Beam.Design.Check`: stress and deflection limits, over exact fractions.

## Main statements

* `Beam.Design.simple_ok`, `cantilever_ok`: the check bounds the stress at every point of
  the beam and the deflection.

## Implementation notes

Limits are data: no safety factor or law is built in. Shear, sideways buckling, supports,
fatigue and vibration are not checked.

## Tags

beam, design, bending stress, deflection limit
-/

namespace Englib

namespace Beam

/-- How the beam is held. -/
inductive Support where
  /-- On two supports, load `point` at mid span. -/
  | simple
  /-- Held at one end, load `point` at the other. -/
  | cantilever
  deriving DecidableEq, Repr

/-- A beam with its loads and limits, in consistent units. -/
structure Design where
  /-- Supports. -/
  support : Support
  /-- Span. -/
  span : ℚ
  /-- Uniform load per unit length. -/
  uniform : ℚ
  /-- Point load. -/
  point : ℚ
  /-- Young's modulus. -/
  modulus : ℚ
  /-- Second moment of area. -/
  inertia : ℚ
  /-- Distance from the axis to the farthest fibre. -/
  fibre : ℚ
  /-- Largest allowed stress. -/
  stress : ℚ
  /-- Largest allowed deflection. -/
  deflection : ℚ

namespace Design

variable (d : Design)

/-- Largest bending moment. -/
def maxMoment : ℚ :=
  match d.support with
  | .simple => d.uniform * d.span ^ 2 / 8 + d.point * d.span / 4
  | .cantilever => d.uniform * d.span ^ 2 / 2 + d.point * d.span

/-- Largest deflection times `EI`. -/
def maxDeflection : ℚ :=
  match d.support with
  | .simple => 5 * d.uniform * d.span ^ 4 / 384 + d.point * d.span ^ 3 / 48
  | .cantilever => d.uniform * d.span ^ 4 / 8 + d.point * d.span ^ 3 / 3

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < d.span ∧ 0 ≤ d.uniform ∧ 0 ≤ d.point ∧ 0 < d.modulus ∧ 0 < d.inertia ∧ 0 < d.fibre

instance decidableSound : Decidable d.Sound := by unfold Sound; infer_instance

/-- **Exact check** of stress and deflection. -/
def Check : Prop :=
  d.Sound ∧ d.maxMoment * d.fibre ≤ d.stress * d.inertia ∧
    d.maxDeflection ≤ d.deflection * (d.modulus * d.inertia)

instance decidableCheck : Decidable d.Check := by unfold Check; infer_instance

variable {d}

private theorem bounds (h : d.Check) {M v y : ℝ} (hy : |y| ≤ d.fibre)
    (hM : |M| ≤ ((d.maxMoment : ℚ) : ℝ))
    (hv : v ≤ ((d.maxDeflection : ℚ) : ℝ) / (d.modulus * d.inertia)) :
    |bendingStress M d.inertia y| ≤ d.stress ∧ v ≤ d.deflection := by
  obtain ⟨⟨-, -, -, hE, hI, -⟩, h1, h2⟩ := h
  have hE' : (0 : ℝ) < d.modulus := by exact_mod_cast hE
  have hI' : (0 : ℝ) < d.inertia := by exact_mod_cast hI
  have h1' : ((d.maxMoment : ℚ) : ℝ) * d.fibre ≤ d.stress * d.inertia := by exact_mod_cast h1
  have h2' : ((d.maxDeflection : ℚ) : ℝ) ≤ d.deflection * (d.modulus * d.inertia) := by
    exact_mod_cast h2
  constructor
  · refine (abs_bendingStress_le hI' hy hM).trans ?_
    rw [div_le_iff₀ hI']
    exact h1'
  · refine hv.trans ?_
    rw [div_le_iff₀ (mul_pos hE' hI')]
    exact h2'

/-- **Beam on two supports**: stress and deflection are within the limits everywhere on
the half span (the other half is symmetric). -/
theorem simple_ok (h : d.Check) (hs : d.support = .simple) {v s M V : ℝ → ℝ}
    (hb : SimpleHalf (d.modulus * d.inertia) d.span d.uniform d.point v s M V) {x y : ℝ}
    (h0 : 0 ≤ x) (hx : x ≤ d.span / 2) (hy : |y| ≤ d.fibre) :
    |bendingStress (M x) d.inertia y| ≤ d.stress ∧ v x ≤ d.deflection := by
  obtain ⟨-, hw, hP, hE, hI, -⟩ := h.1
  have hw' : (0 : ℝ) ≤ d.uniform := by exact_mod_cast hw
  have hP' : (0 : ℝ) ≤ d.point := by exact_mod_cast hP
  have hEI : (0 : ℝ) < d.modulus * d.inertia := by exact_mod_cast mul_pos hE hI
  obtain ⟨hM0, hM⟩ := hb.moment_le hw' hP' h0 hx
  have hv := hb.deflection_le hEI hw' hP' h0 hx
  refine bounds h hy ?_ ?_
  · rw [abs_of_nonneg hM0, maxMoment, hs]
    push_cast
    exact hM
  · rw [maxDeflection, hs]
    push_cast
    exact hv

/-- **Cantilever**: stress and deflection are within the limits everywhere. -/
theorem cantilever_ok (h : d.Check) (hs : d.support = .cantilever) {v s M V : ℝ → ℝ}
    (hb : Cantilever (d.modulus * d.inertia) d.span d.uniform d.point v s M V) {x y : ℝ}
    (h0 : 0 ≤ x) (hx : x ≤ d.span) (hy : |y| ≤ d.fibre) :
    |bendingStress (M x) d.inertia y| ≤ d.stress ∧ v x ≤ d.deflection := by
  obtain ⟨-, hw, hP, hE, hI, -⟩ := h.1
  have hw' : (0 : ℝ) ≤ d.uniform := by exact_mod_cast hw
  have hP' : (0 : ℝ) ≤ d.point := by exact_mod_cast hP
  have hEI : (0 : ℝ) < d.modulus * d.inertia := by exact_mod_cast mul_pos hE hI
  have hM := hb.moment_le hw' hP' h0 hx
  have hv := hb.deflection_le hEI hw' hP' h0 hx
  refine bounds h hy ?_ ?_
  · rw [maxMoment, hs]
    push_cast
    exact hM
  · rw [maxDeflection, hs]
    push_cast
    exact hv

end Design

end Beam

end Englib
