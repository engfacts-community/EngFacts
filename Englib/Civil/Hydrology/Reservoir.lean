/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reservoirs and floods

## Main definitions

* `Hydrology.Routing`: a reservoir whose outflow follows its content.

## Main statements

* `Hydrology.content_eq`: content after a flood.
* `Hydrology.Routing.outflow_le`: **a reservoir never raises the peak of a flood**.

## Implementation notes

One step at a time; the outflow is a fixed share of the content (linear reservoir).

## Tags

hydrology, reservoir, flood
-/

open Finset

namespace Englib

namespace Hydrology

variable {K : Type} [Field K]

/-- Content: what came in minus what went out. -/
theorem content_eq {s i o : ℕ → K} (h : ∀ k, s (k + 1) = s k + i k - o k) (n : ℕ) :
    s n = s 0 + ∑ k ∈ range n, i k - ∑ k ∈ range n, o k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ih, sum_range_succ, sum_range_succ]
    ring

/-- A linear reservoir: content `s`, inflow `i`, outflow `c s`. -/
structure Routing (c : K) (s i : ℕ → K) : Prop where
  /-- Balance of water. -/
  step : ∀ k, s (k + 1) = s k + i k - c * s k

/-- **A reservoir never raises the peak**: if the inflow never exceeds `m`, nor does the outflow. -/
theorem Routing.outflow_le [LinearOrder K] [IsStrictOrderedRing K] {c m : K} {s i : ℕ → K}
    (h : Routing c s i) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hi : ∀ k, i k ≤ m) (hs : c * s 0 ≤ m) (k : ℕ) :
    c * s k ≤ m := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [h.step]
    have a := mul_le_mul_of_nonneg_left (hi k) h0
    have b := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1)
    linarith [show c * (s k + i k - c * s k) = c * i k + (1 - c) * (c * s k) by ring]

end Hydrology

end Englib
