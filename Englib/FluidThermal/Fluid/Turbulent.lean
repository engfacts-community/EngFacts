/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Validity
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turbulent flow in pipes

In fast flow the friction factor is measured, not derived. It is an input here, between two bounds
found by tests.

## Main definitions

* `Fluid.headLoss`: Darcy-Weisbach head loss.
* `Fluid.TurbulentPipe`; `Fluid.TurbulentPipe.Check`: exact bound of the head loss, **inside the
  range of the tests** of the friction factor.

## Main statements

* `Fluid.headLoss_mono`: more friction or more speed, more loss.
* `Fluid.TurbulentPipe.loss_le`: what the check proves.
* `Fluid.TurbulentPipe.not_check_of_not_inHull`: **outside the tests, refused**.
* `Fluid.diameter_fifth`: at the same flow, the loss falls with the fifth power of the diameter.

## Implementation notes

Steady flow in a full round pipe. No formula for the friction factor is built in: the user gives a
bound and the tests that support it. The range check uses the Reynolds number and the relative
roughness, both computed from the data. Bends, valves and water hammer are not covered.

## Tags

turbulent flow, Darcy-Weisbach, friction factor, range of validity
-/

namespace Englib

namespace Fluid

variable {K : Type} [Field K]

/-- Head loss: friction factor `f`, length `L`, diameter `D`, mean speed `V`, gravity `g`. -/
def headLoss (f L D V g : K) : K := f * (L / D) * (V ^ 2 / (2 * g))

/-- **More friction or more speed, more loss.** -/
theorem headLoss_mono [LinearOrder K] [IsStrictOrderedRing K] {f f' L D V V' g : K}
    (hf : 0 ≤ f) (hff : f ≤ f') (hL : 0 ≤ L) (hD : 0 < D) (hV : 0 ≤ V) (hVV : V ≤ V')
    (hg : 0 < g) : headLoss f L D V g ≤ headLoss f' L D V' g := by
  have hr : 0 ≤ L / D := div_nonneg hL hD.le
  have hv : V ^ 2 / (2 * g) ≤ V' ^ 2 / (2 * g) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hV hVV 2) (by linarith)
  have h0 : 0 ≤ V ^ 2 / (2 * g) := div_nonneg (sq_nonneg _) (by linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hff hr) hv h0
    (mul_nonneg (hf.trans hff) hr)

/-- **Fifth power**: with the speed `4 Q / (c D²)`, where `c` stands for `π`. -/
theorem diameter_fifth {f L D Q c g : K} (hD : D ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    headLoss f L D (4 * Q / (c * D ^ 2)) g = 8 * f * L * Q ^ 2 / (c ^ 2 * g * D ^ 5) := by
  unfold headLoss
  field_simp
  ring

/-- A pipe with turbulent flow, in consistent units. -/
structure TurbulentPipe where
  /-- Upper bound of the friction factor, from tests. -/
  friction : ℚ
  /-- Length. -/
  length : ℚ
  /-- Diameter. -/
  diameter : ℚ
  /-- Size of the bumps of the wall. -/
  roughness : ℚ
  /-- Mean speed. -/
  speed : ℚ
  /-- Kinematic viscosity. -/
  viscosity : ℚ
  /-- Gravity. -/
  gravity : ℚ
  /-- Largest allowed head loss. -/
  allowed : ℚ

namespace TurbulentPipe

variable (p : TurbulentPipe)

/-- Reynolds number. -/
def reynolds : ℚ := p.speed * p.diameter / p.viscosity

/-- Relative roughness. -/
def relativeRoughness : ℚ := p.roughness / p.diameter

/-- Conditions of use, computed from the data. -/
def use (others : Validity.Point) : Validity.Point :=
  ("reynolds", p.reynolds) :: ("roughness", p.relativeRoughness) :: others

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 ≤ p.friction ∧ 0 ≤ p.length ∧ 0 < p.diameter ∧ 0 ≤ p.roughness ∧ 0 < p.speed ∧
    0 < p.viscosity ∧ 0 < p.gravity

instance decidableSound : Decidable p.Sound := by unfold Sound; infer_instance

/-- **Exact check**, inside the tests. -/
def Check (tests : List Validity.Point) (others : Validity.Point) : Prop :=
  Validity.InHull tests (p.use others) ∧ p.Sound ∧
    headLoss p.friction p.length p.diameter p.speed p.gravity ≤ p.allowed

instance decidableCheck (tests : List Validity.Point) (others : Validity.Point) :
    Decidable (p.Check tests others) := by unfold Check; infer_instance

variable {p} {tests : List Validity.Point} {others : Validity.Point}

/-- **The loss is allowed**, for every friction factor up to the stated bound. The evidence is
that the real friction factor `f` respects the bound **in range**. -/
theorem loss_le (h : p.Check tests others) {f : ℚ} (hf0 : 0 ≤ f)
    (hf : Validity.InHull tests (p.use others) → f ≤ p.friction) :
    headLoss f p.length p.diameter p.speed p.gravity ≤ p.allowed := by
  obtain ⟨hr, ⟨-, hL, hD, -, hV, -, hg⟩, hc⟩ := h
  exact (headLoss_mono hf0 (hf hr) hL hD hV.le le_rfl hg).trans hc

/-- **Outside the tests: refused.** -/
theorem not_check_of_not_inHull (h : ¬ Validity.InHull tests (p.use others)) :
    ¬ p.Check tests others := fun hc => h hc.1

end TurbulentPipe

end Fluid

end Englib
