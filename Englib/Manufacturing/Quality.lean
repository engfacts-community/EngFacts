/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quality control

## Main definitions

* `Quality.accept`: chance to accept a batch from a sample.
* `Quality.Plan`, `Quality.Plan.Check`: exact check of a sampling plan.

## Main statements

* `Quality.accept_anti`: **worse batches are accepted less often**.
* `Quality.Plan.ok`: both risks are within their limits.
* `Quality.chebyshev`: how many values can be far from the mean.

## Implementation notes

Parts are independent, and the batch is much larger than the sample. No standard is checked.

## Tags

quality, acceptance sampling, Chebyshev
-/

open Finset

namespace Englib

namespace Quality

section Field

variable {K : Type} [Field K]

/-- Chance of exactly `k` bad parts among `n`, each bad with chance `p`. -/
def exact (n k : ℕ) (p : K) : K := n.choose k * p ^ k * (1 - p) ^ (n - k)

/-- Chance of at most `c` bad parts among `n`: the batch is accepted. -/
def accept (n c : ℕ) (p : K) : K := ∑ k ∈ range (c + 1), exact n k p

/-- One more part, good or bad. -/
theorem exact_succ (n k : ℕ) (p : K) :
    exact (n + 1) (k + 1) p = (1 - p) * exact n (k + 1) p + p * exact n k p := by
  unfold exact
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right, pow_succ p k]
  push_cast
  rcases Nat.lt_or_ge k n with h | h
  · have e : n - k = n - (k + 1) + 1 := by omega
    rw [e, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
    ring

/-- One more part, none bad allowed. -/
theorem accept_zero (n : ℕ) (p : K) : accept (n + 1) 0 p = (1 - p) * accept n 0 p := by
  simp [accept, exact, pow_succ']

/-- One more part, good or bad. -/
theorem accept_succ (n c : ℕ) (p : K) :
    accept (n + 1) (c + 1) p = (1 - p) * accept n (c + 1) p + p * accept n c p := by
  have hz := accept_zero n p
  simp only [accept, zero_add, range_one, sum_singleton] at hz
  unfold accept
  rw [sum_range_succ' _ (c + 1), sum_range_succ' (fun k => exact n k p) (c + 1), hz,
    sum_congr rfl fun k _ => exact_succ n k p, sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

end Field

section Order

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q : K}

/-- A chance is never negative. -/
theorem exact_nonneg (n k : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ exact n k p := by
  have : 0 ≤ 1 - p := by linarith
  unfold exact
  positivity

/-- **Worse batches are accepted less often.** -/
theorem accept_anti (n c : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    accept n c q ≤ accept n c p := by
  induction n generalizing c with
  | zero =>
    refine le_of_eq (sum_congr rfl fun k _ => ?_)
    rcases k with _ | k <;> simp [exact]
  | succ n ih =>
    cases c with
    | zero =>
      rw [accept_zero, accept_zero]
      exact mul_le_mul (by linarith) (ih 0)
        (sum_nonneg fun k _ => exact_nonneg n k (h0.trans hpq) h1) (by linarith)
    | succ c =>
      rw [accept_succ, accept_succ]
      have a := mul_le_mul_of_nonneg_left (ih (c + 1)) (show 0 ≤ 1 - q by linarith)
      have b := mul_le_mul_of_nonneg_left (ih c) (h0.trans hpq)
      have d : accept n c p ≤ accept n (c + 1) p := by
        unfold accept
        rw [sum_range_succ _ (c + 1)]
        linarith [exact_nonneg n (c + 1) h0 (hpq.trans h1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr d)]

/-- **Far values are few** (Chebyshev): the number of values at least `d` away from `m`. -/
theorem chebyshev {ι : Type} [Fintype ι] (x : ι → K) (m : K) {d : K} (hd : 0 ≤ d) :
    (#{i | d ≤ |x i - m|} : K) * d ^ 2 ≤ ∑ i, (x i - m) ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun i hi => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _)
  rw [← sq_abs (x i - m)]
  exact pow_le_pow_left₀ hd (mem_filter.mp hi).2 2

end Order

/-- Sampling plan. -/
structure Plan where
  /-- Size of the sample. -/
  size : ℕ
  /-- Number of bad parts still accepted. -/
  allowed : ℕ
  /-- Share of bad parts in a good batch. -/
  good : ℚ
  /-- Largest chance to refuse a good batch. -/
  refuse : ℚ
  /-- Share of bad parts in a bad batch. -/
  bad : ℚ
  /-- Largest chance to accept a bad batch. -/
  miss : ℚ

namespace Plan

variable (c : Plan)

/-- The inputs are in their meaning. -/
def Sound : Prop := 0 ≤ c.good ∧ c.good ≤ 1 ∧ 0 ≤ c.bad ∧ c.bad ≤ 1

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ 1 - c.refuse ≤ accept c.size c.allowed c.good ∧
    accept c.size c.allowed c.bad ≤ c.miss

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- The chance is the same number in the rational and real numbers. -/
theorem cast_accept (n k : ℕ) (p : ℚ) : ((accept n k p : ℚ) : ℝ) = accept n k (p : ℝ) := by
  unfold accept exact
  push_cast
  simp

/-- **Both risks are within their limits**: good batches are rarely refused and bad ones rarely
accepted. -/
theorem ok (h : c.Check) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (p ≤ c.good → 1 - accept c.size c.allowed p ≤ c.refuse) ∧
      (c.bad ≤ p → accept c.size c.allowed p ≤ c.miss) := by
  obtain ⟨⟨-, g1, b0, -⟩, hg, hb⟩ := h
  have hg' : 1 - (c.refuse : ℝ) ≤ accept c.size c.allowed (c.good : ℝ) := by
    rw [← cast_accept]
    exact_mod_cast hg
  have hb' : accept c.size c.allowed (c.bad : ℝ) ≤ c.miss := by
    rw [← cast_accept]
    exact_mod_cast hb
  constructor
  · intro hp
    linarith [accept_anti c.size c.allowed h0 hp (by exact_mod_cast g1)]
  · intro hp
    exact (accept_anti c.size c.allowed (by exact_mod_cast b0) hp h1).trans hb'

end Plan

end Quality

end Englib
