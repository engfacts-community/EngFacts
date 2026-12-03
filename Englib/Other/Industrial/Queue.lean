/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Waiting lines

## Main definitions

* `Queue.IsSteady`: steady shares of time with 0, 1, 2, ... customers.
* `Queue.Line`, `Queue.Line.Check`: exact check of a line with few places.

## Main statements

* `Queue.IsSteady.eq`: the shares form a geometric sequence.
* `Queue.mean`: **mean number of customers** without limit of places.
* `Queue.Line.lost_le`: **share of customers lost**, at most the limit.

## Implementation notes

One server, random arrivals and services (exponential times), steady state.

## Tags

queue, waiting line, M/M/1
-/

open Finset

namespace Englib

namespace Queue

/-- Steady state with at most `N` customers: arrival rate `l`, service rate `m`; `p k` is the share
of time with `k` customers. As many customers come into the states up to `k` as leave them. -/
structure IsSteady {K : Type} [Field K] (l m : K) (N : ℕ) (p : ℕ → K) : Prop where
  /-- Balance of the empty line. -/
  empty : 0 < N → l * p 0 = m * p 1
  /-- Balance in between. -/
  middle : ∀ k, k + 2 ≤ N → (l + m) * p (k + 1) = l * p k + m * p (k + 2)
  /-- The shares add up to one. -/
  total : ∑ k ∈ range (N + 1), p k = 1

namespace IsSteady

variable {K : Type} [Field K] {l m : K} {N : ℕ} {p : ℕ → K}

/-- As many go up as down between neighbouring states. -/
theorem balance (h : IsSteady l m N p) {k : ℕ} (hk : k + 1 ≤ N) : l * p k = m * p (k + 1) := by
  induction k with
  | zero => exact h.empty hk
  | succ k ih => linear_combination h.middle k hk + ih (by omega)

/-- **The shares form a geometric sequence.** -/
theorem eq (h : IsSteady l m N p) (hm : m ≠ 0) {k : ℕ} (hk : k ≤ N) :
    p k = (l / m) ^ k * p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := h.balance hk
    rw [pow_succ, mul_right_comm, ← ih (by omega), mul_div_assoc', eq_div_iff hm]
    linear_combination -e

/-- Share of the time when the line is full, and so share of the customers lost. -/
theorem full (h : IsSteady l m N p) (hm : m ≠ 0) :
    p N * ∑ k ∈ range (N + 1), (l / m) ^ k = (l / m) ^ N := by
  have e : p 0 * ∑ k ∈ range (N + 1), (l / m) ^ k = 1 := by
    rw [← h.total, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    exact (mul_comm _ _).trans (h.eq hm (Nat.lt_succ_iff.mp (mem_range.mp hk))).symm
  rw [h.eq hm le_rfl, mul_assoc, e, mul_one]

end IsSteady

/-- **Mean number of customers** without limit of places, for the load `r` below one. -/
theorem mean {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * ((1 - r) * r ^ k)) (r / (1 - r)) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - r)
  have hr : 1 - r ≠ 0 := by linarith
  convert h using 1
  · funext k
    ring
  · field_simp

/-- A busier line loses more customers. -/
theorem full_mono {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r s : K}
    (h0 : 0 ≤ r) (hrs : r ≤ s) (N : ℕ) :
    r ^ N * ∑ k ∈ range (N + 1), s ^ k ≤ s ^ N * ∑ k ∈ range (N + 1), r ^ k := by
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [hd, pow_add, pow_add]
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hrs d)
    (mul_nonneg (pow_nonneg h0 k) (pow_nonneg (h0.trans hrs) k))
  linarith

/-- Line with few places. -/
structure Line where
  /-- Largest arrival rate. -/
  arrive : ℚ
  /-- Smallest service rate. -/
  serve : ℚ
  /-- Places, the one being served included. -/
  places : ℕ
  /-- Largest allowed share of customers lost. -/
  lost : ℚ

namespace Line

variable (c : Line)

/-- Load. -/
def load : ℚ := c.arrive / c.serve

/-- Share of customers lost. -/
def share : ℚ := c.load ^ c.places / ∑ k ∈ range (c.places + 1), c.load ^ k

/-- **Exact check.** -/
def Check : Prop := 0 ≤ c.arrive ∧ 0 < c.serve ∧ c.share ≤ c.lost

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The share of customers lost is at most the limit**, also with fewer arrivals or faster
service. -/
theorem lost_le (h : c.Check) {l m : ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ l) (hl : l ≤ c.arrive)
    (hm : (c.serve : ℝ) ≤ m) (hp : IsSteady l m c.places p) : p c.places ≤ c.lost := by
  obtain ⟨ha, hs, hc⟩ := h
  have hs' : (0 : ℝ) < c.serve := by exact_mod_cast hs
  have hm0 := hs'.trans_le hm
  have r0 : 0 ≤ l / m := by positivity
  have hrs : l / m ≤ (c.load : ℝ) := by
    simp only [load, Rat.cast_div]
    exact div_le_div₀ (by exact_mod_cast ha) hl hs' hm
  have s0 : (0 : ℝ) ≤ c.load := r0.trans hrs
  have one (r : ℝ) (hr : 0 ≤ r) : 0 < ∑ k ∈ range (c.places + 1), r ^ k := by
    rw [sum_range_succ']
    have := sum_nonneg fun k (_ : k ∈ range c.places) => pow_nonneg hr (k + 1)
    simp only [pow_zero]
    linarith
  have hfull := hp.full hm0.ne'
  have e : p c.places = (l / m) ^ c.places / ∑ k ∈ range (c.places + 1), (l / m) ^ k := by
    rw [eq_div_iff (one _ r0).ne']
    exact hfull
  have hc' : (c.load : ℝ) ^ c.places / ∑ k ∈ range (c.places + 1), (c.load : ℝ) ^ k ≤ c.lost := by
    have := (Rat.cast_le (K := ℝ)).mpr hc
    simpa [share] using this
  refine le_trans ?_ hc'
  rw [e, div_le_div_iff₀ (one _ r0) (one _ s0)]
  exact full_mono r0 hrs _

end Line

end Queue

end Englib
