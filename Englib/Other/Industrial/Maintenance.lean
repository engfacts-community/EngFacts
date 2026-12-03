/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machines that break down

## Main definitions

* `Maintenance.IsSteady`: steady shares of time working and broken.

## Main statements

* `Maintenance.IsSteady.availability`: share of the time a machine works.
* `Maintenance.mean_times`: the same from mean times.
* `Maintenance.line_le`: **a line is never faster than its slowest machine**.
* `Maintenance.best_period`: **best time between planned stops**.

## Implementation notes

Constant failure and repair rates. A planned stop costs `a`; waiting a time `t` costs `b t²`.

## Tags

availability, repair, maintenance
-/

namespace Englib

namespace Maintenance

variable {K : Type} [Field K]

/-- Shares of time working `u` and broken `d`; failure rate `l`, repair rate `m`. -/
structure IsSteady (l m u d : K) : Prop where
  /-- As many failures as repairs. -/
  balance : l * u = m * d
  /-- The shares add up to one. -/
  total : u + d = 1

/-- **Share of the time a machine works.** -/
theorem IsSteady.availability {l m u d : K} (h : IsSteady l m u d) (hs : l + m ≠ 0) :
    u = m / (l + m) := by
  rw [eq_div_iff hs]
  linear_combination h.balance + m * h.total

/-- The same from the mean time to fail `F` and the mean time to repair `R`. -/
theorem mean_times {F R : K} (hF : F ≠ 0) (hR : R ≠ 0) (hs : F + R ≠ 0) :
    (1 / R) / (1 / F + 1 / R) = F / (F + R) := by
  have : 1 / F + 1 / R = (F + R) / (F * R) := by
    field_simp
    ring
  rw [this]
  field_simp

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **A line is never faster than its slowest machine**: parts pass through each machine, which
works a share `u i` of the time at the speed `s i`. -/
theorem line_le {ι : Type} {s u : ι → K} {flow : K} (h : ∀ i, flow ≤ s i * u i)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, u i ≤ 1) (i : ι) : flow ≤ s i :=
  (h i).trans (mul_le_of_le_one_right (hs i) (hu i))

/-- **Best time between planned stops**: cost per time `a / t + b t`, least when `b T² = a`. -/
theorem best_period {a b t T : K} (hb : 0 ≤ b) (ht : 0 < t) (he : b * T ^ 2 = a) :
    a / T + b * T ≤ a / t + b * t := by
  have e : a / t + b * t - (a / T + b * T) = b * (t - T) ^ 2 / t := by
    rw [← he]
    field_simp
    ring
  have : 0 ≤ b * (t - T) ^ 2 / t := by positivity
  linarith

end Maintenance

end Englib
