/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Validity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pumps

A pump gives less head when the flow is larger; the pipes ask for more. The flow settles where
the two are equal.

## Main definitions

* `Fluid.Pump`: pump curve from tests, pipes, suction side and motor.
* `Fluid.Pump.Check`: exact check that the flow lies in a bracket, **inside the tests**, that the
  water does not boil at the suction, and that the motor is strong enough.

## Main statements

* `Fluid.operating_mem`: the flow lies in the bracket, whatever the exact curves.
* `Fluid.exists_operating`: there is such a flow, for continuous curves.
* `Fluid.Pump.flow_mem`, `Fluid.Pump.suction_ok`, `Fluid.Pump.power_le`: what the check proves.
* `Fluid.Pump.not_check_of_not_inHull`: **outside the tests, refused**.

## Implementation notes

Steady flow. The real curves are only known at the two ends of the bracket, within given
errors: evidence. The head must fall with the flow: pumps with a rising curve at small flow are
outside the statement. Starting, water hammer and several pumps together are not covered.

## Tags

pump, operating point, cavitation, NPSH, range of validity
-/

namespace Englib

namespace Fluid

open Set

/-- **The flow lies in the bracket** if the pump is above the pipes at its start and below at
its end. -/
theorem operating_mem {pump pipes : ℝ → ℝ} (hp : AntitoneOn pump (Ici 0))
    (hs : StrictMonoOn pipes (Ici 0)) {lo hi q : ℝ} (hl : 0 ≤ lo) (hh : 0 ≤ hi) (hq : 0 ≤ q)
    (h1 : pipes lo ≤ pump lo) (h2 : pump hi ≤ pipes hi) (h : pump q = pipes q) :
    lo ≤ q ∧ q ≤ hi := by
  constructor
  · by_contra hlt
    have hlt := not_le.mp hlt
    have a := hp hq hl hlt.le
    have b := hs hq hl hlt
    linarith
  · by_contra hlt
    have hlt := not_le.mp hlt
    have a := hp hh hq hlt.le
    have b := hs hh hq hlt
    linarith

/-- There is a flow where the two are equal. -/
theorem exists_operating {pump pipes : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (hp : ContinuousOn pump (Icc lo hi)) (hs : ContinuousOn pipes (Icc lo hi))
    (h1 : pipes lo ≤ pump lo) (h2 : pump hi ≤ pipes hi) :
    ∃ q ∈ Icc lo hi, pump q = pipes q := by
  obtain ⟨q, hq, e⟩ := intermediate_value_Icc' hle (hp.sub hs)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h2, by simpa using h1⟩)
  exact ⟨q, hq, sub_eq_zero.mp e⟩

/-- A pump with its pipes. Heads in length of fluid, consistent units. -/
structure Pump where
  /-- Head of the pump without flow, from the tests. -/
  shutoff : ℚ
  /-- Fall of the head: the curve is `shutoff - fall * Q²`. -/
  fall : ℚ
  /-- Largest error of the curve. -/
  curveError : ℚ
  /-- Height to overcome. -/
  static : ℚ
  /-- Resistance of the pipes: the loss is `loss * Q²`. -/
  loss : ℚ
  /-- Largest error of the head asked by the pipes. -/
  pipeError : ℚ
  /-- Suction head above boiling (NPSH), without flow. -/
  suction : ℚ
  /-- Resistance of the suction pipe. -/
  suctionLoss : ℚ
  /-- Largest suction head that the pump requires in the bracket. -/
  required : ℚ
  /-- Margin on the suction head. -/
  margin : ℚ
  /-- Weight of the fluid per unit volume. -/
  weight : ℚ
  /-- Smallest efficiency in the bracket. -/
  efficiency : ℚ
  /-- Power of the motor. -/
  motor : ℚ
  /-- Start of the bracket of the flow. -/
  lo : ℚ
  /-- End of the bracket. -/
  hi : ℚ

namespace Pump

variable (p : Pump)

/-- Pump curve. -/
def curve (q : ℚ) : ℚ := p.shutoff - p.fall * q ^ 2

/-- Head asked by the pipes. -/
def pipes (q : ℚ) : ℚ := p.static + p.loss * q ^ 2

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 ≤ p.fall ∧ 0 ≤ p.curveError ∧ 0 ≤ p.loss ∧ 0 ≤ p.pipeError ∧ 0 ≤ p.suctionLoss ∧
    0 ≤ p.margin ∧ 0 < p.weight ∧ 0 < p.efficiency ∧ p.efficiency ≤ 1 ∧ 0 < p.lo ∧ p.lo ≤ p.hi

instance decidableSound : Decidable p.Sound := by unfold Sound; infer_instance

/-- The bracket holds, errors included. -/
def Bracket : Prop :=
  p.pipes p.lo + p.pipeError ≤ p.curve p.lo - p.curveError ∧
    p.curve p.hi + p.curveError ≤ p.pipes p.hi - p.pipeError

instance decidableBracket : Decidable p.Bracket := by unfold Bracket; infer_instance

/-- Enough suction head at the largest flow. -/
def Suction : Prop := p.required + p.margin ≤ p.suction - p.suctionLoss * p.hi ^ 2

instance decidableSuction : Decidable p.Suction := by unfold Suction; infer_instance

/-- Motor strong enough. -/
def Motor : Prop := p.weight * p.hi * (p.curve p.lo + p.curveError) ≤ p.motor * p.efficiency

instance decidableMotor : Decidable p.Motor := by unfold Motor; infer_instance

/-- **Exact check**: both ends of the bracket are between two tests. -/
def Check (tests : List Validity.Point) (others : Validity.Point) : Prop :=
  (Validity.InHull tests (("flow", p.lo) :: others) ∧
    Validity.InHull tests (("flow", p.hi) :: others)) ∧
  p.Sound ∧ p.Bracket ∧ p.Suction ∧ p.Motor

instance decidableCheck (tests : List Validity.Point) (others : Validity.Point) :
    Decidable (p.Check tests others) := by unfold Check; infer_instance

/-- What tests and calculations must show about the real curves `pump` and `pipes`. -/
structure Evidence (pump pipes : ℝ → ℝ) : Prop where
  /-- The head falls with the flow. -/
  falls : AntitoneOn pump (Ici 0)
  /-- The pipes ask for more with more flow. -/
  rises : StrictMonoOn pipes (Ici 0)
  /-- Error of the curve at the start. -/
  curve_lo : |pump p.lo - p.curve p.lo| ≤ p.curveError
  /-- Error of the curve at the end. -/
  curve_hi : |pump p.hi - p.curve p.hi| ≤ p.curveError
  /-- Error of the pipes at the start. -/
  pipes_lo : |pipes p.lo - p.pipes p.lo| ≤ p.pipeError
  /-- Error of the pipes at the end. -/
  pipes_hi : |pipes p.hi - p.pipes p.hi| ≤ p.pipeError

variable {p} {tests : List Validity.Point} {others : Validity.Point} {pump pipes : ℝ → ℝ}

/-- At the ends of the bracket, the real curves are ordered. -/
theorem ends (h : p.Check tests others) (e : p.Evidence pump pipes) :
    pipes p.lo ≤ pump p.lo ∧ pump p.hi ≤ pipes p.hi := by
  obtain ⟨b1, b2⟩ := h.2.2.1
  have b1' : (p.pipes p.lo : ℝ) + p.pipeError ≤ p.curve p.lo - p.curveError := by exact_mod_cast b1
  have b2' : (p.curve p.hi : ℝ) + p.curveError ≤ p.pipes p.hi - p.pipeError := by exact_mod_cast b2
  have c1 := abs_le.mp e.curve_lo
  have c2 := abs_le.mp e.curve_hi
  have c3 := abs_le.mp e.pipes_lo
  have c4 := abs_le.mp e.pipes_hi
  constructor <;> linarith

private theorem lo_pos (h : p.Check tests others) : (0 : ℝ) < p.lo ∧ (p.lo : ℝ) ≤ p.hi := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2⟩ := h.2.1
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **The flow lies in the bracket.** -/
theorem flow_mem (h : p.Check tests others) (e : p.Evidence pump pipes) {q : ℝ} (hq : 0 ≤ q)
    (ho : pump q = pipes q) : p.lo ≤ q ∧ q ≤ p.hi := by
  obtain ⟨h0, hle⟩ := lo_pos h
  obtain ⟨h1, h2⟩ := ends h e
  exact operating_mem e.falls e.rises h0.le (h0.le.trans hle) hq h1 h2 ho

/-- **Enough suction head at every flow of the bracket.** -/
theorem suction_ok (h : p.Check tests others) {q : ℝ} (hq : 0 ≤ q) (hi : q ≤ p.hi) :
    (p.required : ℝ) + p.margin ≤ p.suction - p.suctionLoss * q ^ 2 := by
  have hs : (p.required : ℝ) + p.margin ≤ p.suction - p.suctionLoss * (p.hi : ℝ) ^ 2 := by
    exact_mod_cast h.2.2.2.1
  have hl : (0 : ℝ) ≤ p.suctionLoss := by exact_mod_cast h.2.1.2.2.2.2.1
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hi 2) hl
  linarith

/-- **The motor is strong enough**: power taken at any flow of the bracket, for an efficiency
`η` at least the given one, if the head is not negative. -/
theorem power_le (h : p.Check tests others) (e : p.Evidence pump pipes) {q η : ℝ}
    (hlo : p.lo ≤ q) (hhi : q ≤ p.hi) (hη : p.efficiency ≤ η) (hH : 0 ≤ pump q) :
    p.weight * q * pump q / η ≤ p.motor := by
  obtain ⟨h0, -⟩ := lo_pos h
  have hw : (0 : ℝ) < p.weight := by exact_mod_cast h.2.1.2.2.2.2.2.2.1
  have hη0 : (0 : ℝ) < p.efficiency := by exact_mod_cast h.2.1.2.2.2.2.2.2.2.1
  have hm : (p.weight : ℝ) * p.hi * (p.curve p.lo + p.curveError) ≤ p.motor * p.efficiency := by
    exact_mod_cast h.2.2.2.2
  have hq0 : 0 ≤ q := h0.le.trans hlo
  have hcap : pump q ≤ p.curve p.lo + p.curveError := by
    have a := e.falls (mem_Ici.mpr h0.le) (mem_Ici.mpr hq0) hlo
    have b := (abs_le.mp e.curve_lo).2
    linarith
  have hP : p.weight * q * pump q ≤ p.weight * p.hi * (p.curve p.lo + p.curveError) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hhi hw.le) hcap hH
      (mul_nonneg hw.le (hq0.trans hhi))
  have hP0 : 0 ≤ p.weight * q * pump q := mul_nonneg (mul_nonneg hw.le hq0) hH
  have hM : (0 : ℝ) ≤ p.motor := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.mp hn) hη0
    linarith
  rw [div_le_iff₀ (hη0.trans_le hη)]
  have := mul_le_mul_of_nonneg_left hη hM
  linarith

/-- **Outside the tests: refused.** -/
theorem not_check_of_not_inHull {f : ℚ} (hf : f = p.lo ∨ f = p.hi)
    (h : ¬ Validity.InHull tests (("flow", f) :: others)) : ¬ p.Check tests others := by
  intro hc
  rcases hf with rfl | rfl
  · exact h hc.1.1
  · exact h hc.1.2

end Pump

end Fluid

end Englib
