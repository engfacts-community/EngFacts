/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Biomedical.Pharmacokinetics
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Check of repeated doses

## Main definitions

* `Dosing.Plan`, `Dosing.Plan.Check`: exact check.

## Main statements

* `Dosing.Plan.peak_le`: **no peak is above the limit**; `trough_ge`: enough is left later.

## Implementation notes

Equal doses at equal times, a fixed share kept in between. Model only, **not medical
advice**: the share must come from measurements.

## Tags

dose, therapeutic window
-/

open Finset

namespace Englib

namespace Dosing

/-- Repeated doses. -/
structure Plan where
  /-- Rise of the concentration after one dose. -/
  dose : ℚ
  /-- Smallest share kept until the next dose. -/
  keepLow : ℚ
  /-- Largest share kept until the next dose. -/
  keepHigh : ℚ
  /-- Number of doses after which the drug must work. -/
  after : ℕ
  /-- Lowest concentration that works. -/
  low : ℚ
  /-- Highest allowed concentration. -/
  high : ℚ

namespace Plan

variable (c : Plan)

/-- The inputs are in their meaning. -/
def Sound : Prop := 0 ≤ c.dose ∧ 0 ≤ c.keepLow ∧ c.keepLow ≤ c.keepHigh ∧ c.keepHigh < 1

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ c.dose / (1 - c.keepHigh) ≤ c.high ∧
    c.low ≤ c.keepLow * peak c.dose c.keepLow c.after

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

end Plan

/-- More is left when a larger share is kept. -/
theorem peak_le_peak {d r s : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) :
    peak d r n ≤ peak d s n := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak_succ, peak_succ]
    have h0 : 0 ≤ peak d r n := by
      unfold peak
      positivity
    linarith [mul_le_mul hrs ih h0 (hr.trans hrs)]

namespace Plan

variable {c : Plan}

/-- **No peak is above the limit.** -/
theorem peak_le (h : c.Check) {r : ℝ} (hl : (c.keepLow : ℝ) ≤ r) (hr : r ≤ c.keepHigh) (n : ℕ) :
    peak (c.dose : ℝ) r n ≤ c.high := by
  obtain ⟨⟨d0, k0, -, k1⟩, hh, -⟩ := h
  have d0' : (0 : ℝ) ≤ c.dose := by exact_mod_cast d0
  have k0' : (0 : ℝ) ≤ c.keepLow := by exact_mod_cast k0
  have k1' : (c.keepHigh : ℝ) < 1 := by exact_mod_cast k1
  have hh' : (c.dose : ℝ) / (1 - c.keepHigh) ≤ c.high := by exact_mod_cast hh
  refine (peak_le_peak d0' (k0'.trans hl) hr n).trans ?_
  exact (Dosing.peak_le d0' ((k0'.trans hl).trans hr) k1' n).trans hh'

/-- **Enough is left** just before every later dose. -/
theorem trough_ge (h : c.Check) {r : ℝ} (hl : (c.keepLow : ℝ) ≤ r) {n : ℕ} (hn : c.after ≤ n) :
    (c.low : ℝ) ≤ r * peak (c.dose : ℝ) r n := by
  obtain ⟨⟨d0, k0, -, -⟩, -, ht⟩ := h
  have d0' : (0 : ℝ) ≤ c.dose := by exact_mod_cast d0
  have k0' : (0 : ℝ) ≤ c.keepLow := by exact_mod_cast k0
  have ht' : (c.low : ℝ) ≤ c.keepLow * peak (c.dose : ℝ) (c.keepLow : ℝ) c.after := by
    have := (Rat.cast_le (K := ℝ)).mpr ht
    simpa [peak] using this
  have m := (monotone_nat_of_le_succ fun k => peak_mono d0' k0' k) hn
  have m2 := m.trans (peak_le_peak d0' k0' hl n)
  have p0 : 0 ≤ peak (c.dose : ℝ) (c.keepLow : ℝ) c.after := by
    unfold peak
    positivity
  exact ht'.trans (mul_le_mul hl m2 p0 (k0'.trans hl))

end Plan

end Dosing

end Englib
