/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Diodes

## Main definitions

* `Diode.current`: current of a diode (Shockley).
* `Diode.IsOperating`: diode with a resistor and a source.

## Main statements

* `Diode.exists_unique`: **the circuit has exactly one operating point**;
  `IsOperating.mem`: bracket.
* `Diode.current_gt`: the current blocked in reverse is small.

## Implementation notes

Constant temperature; breakdown in reverse is not modelled.

## Tags

diode, Shockley, operating point
-/

namespace Englib

namespace Diode

/-- Current at the voltage `V`: saturation current `s`, thermal voltage `n`. -/
noncomputable def current (s n V : ℝ) : ℝ := s * (Real.exp (V / n) - 1)

variable {s n R E V W : ℝ}

/-- In reverse the current never exceeds the saturation current. -/
theorem current_gt (hs : 0 < s) (V : ℝ) : -s < current s n V := by
  have := mul_pos hs (Real.exp_pos (V / n))
  unfold current
  linarith

/-- More voltage, more current. -/
theorem current_strictMono (hs : 0 < s) (hn : 0 < n) : StrictMono (current s n) := by
  intro a b hab
  have := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hab hn)
  have := mul_lt_mul_of_pos_left this hs
  unfold current
  linarith

/-- Diode in series with the resistance `R` and the source `E`. -/
def IsOperating (s n R E V : ℝ) : Prop := R * current s n V + V = E

/-- **There is only one operating point.** -/
theorem IsOperating.unique (hs : 0 < s) (hn : 0 < n) (hR : 0 ≤ R) (hV : IsOperating s n R E V)
    (hW : IsOperating s n R E W) : V = W := by
  have key {a b : ℝ} (hab : a < b) : R * current s n a + a < R * current s n b + b := by
    have := mul_le_mul_of_nonneg_left (current_strictMono hs hn hab).le hR
    linarith
  rcases lt_trichotomy V W with h | h | h
  · exact absurd (hV.trans hW.symm) (key h).ne
  · exact h
  · exact absurd (hW.trans hV.symm) (key h).ne

/-- **The circuit has exactly one operating point**, between no voltage and that of the source. -/
theorem exists_unique (hs : 0 < s) (hn : 0 < n) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    ∃! V, IsOperating s n R E V ∧ 0 ≤ V ∧ V ≤ E := by
  have hc : ContinuousOn (fun V => R * current s n V + V) (Set.Icc 0 E) := by
    unfold current
    fun_prop
  have h0 : R * current s n 0 + 0 ≤ E := by simpa [current] using hE
  have h1 : E ≤ R * current s n E + E := by
    have : 0 ≤ current s n E := by
      have := (current_strictMono hs hn).monotone hE
      simpa [current] using this
    nlinarith [mul_nonneg hR this]
  obtain ⟨V, hV, he⟩ := intermediate_value_Icc hE hc ⟨h0, h1⟩
  exact ⟨V, ⟨he, hV.1, hV.2⟩, fun W hW => IsOperating.unique hs hn hR hW.1 he⟩

/-- Bracket: if the voltage `a` asks for less than the source and `b` for more, the operating point
is between them. -/
theorem IsOperating.mem {a b : ℝ} (hs : 0 < s) (hn : 0 < n) (hR : 0 ≤ R)
    (h : IsOperating s n R E V) (ha : R * current s n a + a ≤ E)
    (hb : E ≤ R * current s n b + b) : a ≤ V ∧ V ≤ b := by
  have key {a b : ℝ} (hab : a < b) : R * current s n a + a < R * current s n b + b := by
    have := mul_le_mul_of_nonneg_left (current_strictMono hs hn hab).le hR
    linarith
  unfold IsOperating at h
  constructor
  · by_contra hlt
    linarith [key (not_le.mp hlt)]
  · by_contra hlt
    linarith [key (not_le.mp hlt)]

end Diode

end Englib
