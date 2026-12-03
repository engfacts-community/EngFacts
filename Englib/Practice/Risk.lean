/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Risk of an accident with several causes

## Main definitions

* `Risk.chance`: chance of a combination of failures; `Risk.accident`: chance of the accident.
* `Risk.Study`, `Risk.Study.Check`: exact check.

## Main statements

* `Risk.chance_all`: chance that all parts of a set fail.
* `Risk.accident_le`: **the chance of the accident is at most the sum over the causes**.
* `Risk.Study.ok`: what the check proves.

## Implementation notes

Parts fail independently: **a common cause (fire, flood, wrong design) breaks this**, and must be a
part of its own. Each cause is a set of parts that must all fail.

## Tags

risk, fault tree, cut set
-/

open Finset

namespace Englib

namespace Risk

section Field

variable {n : ℕ} {K : Type} [Field K]

/-- Chance of the combination `w` (true: the part fails), for failure chances `p`. -/
def chance (p : Fin n → K) (w : Fin n → Bool) : K := ∏ i, if w i then p i else 1 - p i

/-- **Chance that all parts of `c` fail**: the product of their chances. -/
theorem chance_all (p : Fin n → K) (c : Finset (Fin n)) :
    ∑ w with ∀ i ∈ c, w i = true, chance p w = ∏ i ∈ c, p i := by
  have e (w : Fin n → Bool) : (if ∀ i ∈ c, w i = true then chance p w else 0) =
      ∏ i, if i ∈ c ∧ w i = false then 0 else if w i then p i else 1 - p i := by
    split_ifs with h
    · refine prod_congr rfl fun i _ => ?_
      have hn : ¬ (i ∈ c ∧ w i = false) := by
        rintro ⟨hi, hw⟩
        simp [h i hi] at hw
      simp only [hn, ite_false]
    · push Not at h
      obtain ⟨i, hi, hw⟩ := h
      refine (prod_eq_zero (mem_univ i) ?_).symm
      rw [ite_eq_left ⟨hi, by simpa using hw⟩]
  rw [sum_filter, sum_congr rfl fun w _ => e w,
    ← Fintype.prod_sum fun (i : Fin n) (b : Bool) =>
      if i ∈ c ∧ b = false then (0 : K) else if b then p i else 1 - p i]
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ c)]
  have a : ∏ i with i ∈ c, ∑ b : Bool,
      (if i ∈ c ∧ b = false then (0 : K) else if b then p i else 1 - p i) = ∏ i ∈ c, p i := by
    rw [filter_mem_eq_inter, univ_inter]
    refine prod_congr rfl fun i hi => ?_
    simp [hi]
  have b : ∏ i with i ∉ c, ∑ b : Bool,
      (if i ∈ c ∧ b = false then (0 : K) else if b then p i else 1 - p i) = 1 := by
    refine prod_eq_one fun i hi => ?_
    simp [(mem_filter.mp hi).2]
  rw [a, b, mul_one]

/-- Chance of the accident: some cause has all its parts failed. -/
def accident (p : Fin n → K) (causes : List (Finset (Fin n))) : K :=
  ∑ w with ∃ c ∈ causes, ∀ i ∈ c, w i = true, chance p w

end Field

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A chance is never negative. -/
theorem chance_nonneg {p : Fin n → K} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (w : Fin n → Bool) : 0 ≤ chance p w := by
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact h0 i
  · linarith [h1 i]

/-- **The chance of the accident is at most the sum over the causes.** -/
theorem accident_le {p : Fin n → K} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (causes : List (Finset (Fin n))) :
    accident p causes ≤ (causes.map fun c => ∏ i ∈ c, p i).sum := by
  induction causes with
  | nil => simp [accident]
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, ← chance_all]
    refine le_trans ?_ (add_le_add le_rfl ih)
    unfold accident
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have := chance_nonneg h0 h1 w
    by_cases a : ∀ i ∈ c, w i = true
    · rw [ite_eq_left a, ite_eq_left ⟨c, List.mem_cons_self, a⟩]
      split_ifs <;> linarith
    · rw [ite_eq_right a, zero_add]
      by_cases b : ∃ c ∈ l, ∀ i ∈ c, w i = true
      · obtain ⟨d, hd, hw⟩ := b
        rw [ite_eq_left ⟨d, List.mem_cons_of_mem _ hd, hw⟩, ite_eq_left ⟨d, hd, hw⟩]
      · rw [ite_eq_right b, ite_eq_right]
        rintro ⟨d, hd, hw⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact a hw
        · exact b ⟨d, hd, hw⟩

/-- Study to check. -/
structure Study (n : ℕ) where
  /-- Largest chance that each part fails. -/
  part : Fin n → ℚ
  /-- Causes of the accident: sets of parts that all fail. -/
  causes : List (Finset (Fin n))
  /-- Largest allowed chance of the accident. -/
  limit : ℚ

namespace Study

variable (c : Study n)

/-- Sum over the causes. -/
def bound : ℚ := (c.causes.map fun s => ∏ i ∈ s, c.part i).sum

/-- **Exact check.** -/
def Check : Prop := (∀ i, 0 ≤ c.part i ∧ c.part i ≤ 1) ∧ c.bound ≤ c.limit

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

/-- **The chance of the accident is at most the limit**, also with better parts. -/
theorem ok (h : c.Check) {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ c.part i) :
    accident p c.causes ≤ c.limit := by
  have h1 (i : Fin n) : p i ≤ 1 := (hp i).trans (by exact_mod_cast (h.1 i).2)
  refine (accident_le h0 h1 _).trans ?_
  have e : ((c.bound : ℚ) : ℝ) = (c.causes.map fun s => ∏ i ∈ s, (c.part i : ℝ)).sum := by
    unfold bound
    induction c.causes with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Rat.cast_add, ih]
      push_cast
      rfl
  have b : ((c.bound : ℚ) : ℝ) ≤ c.limit := by exact_mod_cast h.2
  refine le_trans ?_ b
  rw [e]
  refine List.sum_le_sum fun s _ => ?_
  exact prod_le_prod₀ (fun i _ => h0 i) fun i _ => hp i

end Study

end Risk

end Englib
