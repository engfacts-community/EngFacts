/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neutron generations in a multiplying medium

## Main definitions

* `Nuclear.generation`: neutrons per generation, `n (t+1) = k n t + s`.

## Main statements

* `Nuclear.generation_le`: if `k ≤ 1 − m` with `m > 0`, then `n t ≤ n 0 + s / m` for ever.
* `Nuclear.generation_le_pow`: without a source, `n t ≤ (1 − m)^t n 0`.
* `Nuclear.le_generation`: if `1 ≤ k`, then `n t ≥ n 0 + t s`: with a source, no bound exists.

## Implementation notes

One effective multiplication factor `k`, constant in time; no delayed
neutrons, no feedback, no space or energy dependence. `s` is the number of
source neutrons per generation.

## Tags

nuclear engineering, criticality, subcritical multiplication, k_eff
-/

namespace EngFacts

namespace Nuclear

variable {K : Type} [Field K]

/-- Neutrons in generation `t`: factor `k`, source `s` per generation, `n₀` at the start. -/
def generation (k s n₀ : K) : ℕ → K
  | 0 => n₀
  | t + 1 => k * generation k s n₀ t + s

variable [LinearOrder K] [IsStrictOrderedRing K] {k s n₀ m : K}

/-- The number of neutrons is never negative. -/
theorem generation_nonneg (hk : 0 ≤ k) (hs : 0 ≤ s) (hn : 0 ≤ n₀) (t : ℕ) :
    0 ≤ generation k s n₀ t := by
  induction t with
  | zero => exact hn
  | succ t ih => exact add_nonneg (mul_nonneg hk ih) hs

/-- **A margin `m` below `1` bounds the neutron population for ever.** -/
theorem generation_le (hk : 0 ≤ k) (hm : 0 < m) (hkm : k ≤ 1 - m) (hs : 0 ≤ s) (hn : 0 ≤ n₀)
    (t : ℕ) : generation k s n₀ t ≤ n₀ + s / m := by
  induction t with
  | zero => exact le_add_of_nonneg_right (div_nonneg hs hm.le)
  | succ t ih =>
    have hB : 0 ≤ n₀ + s / m := add_nonneg hn (div_nonneg hs hm.le)
    have h1 := mul_le_mul_of_nonneg_left ih hk
    have h2 := mul_le_mul_of_nonneg_right hkm hB
    have e : m * (s / m) = s := mul_div_cancel₀ s hm.ne'
    have h3 := mul_nonneg hm.le hn
    simp only [generation]
    linarith

/-- Without a source the population decreases at least like `(1 − m)^t`. -/
theorem generation_le_pow (hk : 0 ≤ k) (hkm : k ≤ 1 - m) (hn : 0 ≤ n₀) (t : ℕ) :
    generation k 0 n₀ t ≤ (1 - m) ^ t * n₀ := by
  induction t with
  | zero => simp [generation]
  | succ t ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (hk.trans hkm)
    have h2 := mul_le_mul_of_nonneg_right hkm (generation_nonneg hk le_rfl hn t)
    simp only [generation, pow_succ]
    linarith

/-- At `k ≥ 1` the population grows at least linearly with the source. -/
theorem le_generation (hk : 1 ≤ k) (hs : 0 ≤ s) (hn : 0 ≤ n₀) (t : ℕ) :
    n₀ + t * s ≤ generation k s n₀ t := by
  induction t with
  | zero => simp [generation]
  | succ t ih =>
    have h := mul_le_mul_of_nonneg_right hk (generation_nonneg (zero_le_one.trans hk) hs hn t)
    simp only [generation]
    push_cast
    linarith

end Nuclear

end EngFacts
