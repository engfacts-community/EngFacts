/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separating a mixture into vapour and liquid

A feed with fractions `z i` splits into vapour (a share `v` of the total) and liquid. At
equilibrium the vapour fraction of each substance is `k i` times its liquid fraction.

## Main definitions

* `Flash.IsSplit`: balances and equilibrium.
* `Flash.residual`: the Rachford-Rice function.
* `Flash.Feed`, `Flash.Feed.Check`: exact check of a bracket of the share of vapour.

## Main statements

* `Flash.IsSplit.residual_eq_zero`: every split solves the Rachford-Rice equation.
* `Flash.residual_lt`: it strictly falls, so **there is at most one split**.
* `Flash.Feed.share_mem`: **every split lies in the checked bracket**;
  `Flash.Feed.exists_split`: there is one.
* `Flash.fenske`: each ideal stage multiplies the ratio of two substances by their relative
  volatility.

## Implementation notes

One ideal stage. The numbers `k i` hold at one temperature and pressure and are evidence; they are
constants here, independent of the composition.

## Tags

separation, distillation, flash, Rachford-Rice, Fenske
-/

open Finset

namespace Englib

namespace Flash

variable {n : ℕ}

/-- Rachford-Rice function. -/
def residual {K : Type} [Field K] (z k : Fin n → K) (v : K) : K :=
  ∑ i, z i * (k i - 1) / (1 + v * (k i - 1))

/-- A split into a share `v` of vapour `y` and liquid `x`. -/
structure IsSplit (z k x y : Fin n → ℝ) (v : ℝ) : Prop where
  /-- Balance of each substance. -/
  balance : ∀ i, z i = (1 - v) * x i + v * y i
  /-- Equilibrium. -/
  equilibrium : ∀ i, y i = k i * x i
  /-- Liquid fractions sum to one. -/
  sum_x : ∑ i, x i = 1
  /-- Vapour fractions sum to one. -/
  sum_y : ∑ i, y i = 1
  /-- The share. -/
  nonneg : 0 ≤ v
  /-- The share. -/
  le_one : v ≤ 1

variable {z k x y : Fin n → ℝ} {v w : ℝ}

theorem den_pos {a : ℝ} (ha : 0 < a) (h0 : 0 ≤ v) (h1 : v ≤ 1) : 0 < 1 + v * (a - 1) := by
  rcases h0.eq_or_lt with rfl | h
  · norm_num
  · have := mul_pos h ha
    linarith

/-- **Every split solves the equation.** -/
theorem IsSplit.residual_eq_zero (h : IsSplit z k x y v) (hk : ∀ i, 0 < k i) :
    residual z k v = 0 := by
  have e : ∀ i, z i * (k i - 1) / (1 + v * (k i - 1)) = y i - x i := fun i => by
    have hd := (den_pos (hk i) h.nonneg h.le_one).ne'
    rw [div_eq_iff hd, h.balance i, h.equilibrium i]
    ring
  unfold residual
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, h.sum_x, h.sum_y, sub_self]

/-- **The function strictly falls**, if a substance that is present has `k i ≠ 1`. -/
theorem residual_lt (hz : ∀ i, 0 ≤ z i) (hk : ∀ i, 0 < k i) (hne : ∃ i, 0 < z i ∧ k i ≠ 1)
    (h0 : 0 ≤ v) (hvw : v < w) (h1 : w ≤ 1) : residual z k w < residual z k v := by
  have e : ∀ i, z i * (k i - 1) / (1 + v * (k i - 1)) - z i * (k i - 1) / (1 + w * (k i - 1)) =
      z i * (k i - 1) ^ 2 * (w - v) / ((1 + v * (k i - 1)) * (1 + w * (k i - 1))) := fun i => by
    have a := (den_pos (hk i) h0 (hvw.le.trans h1)).ne'
    have b := (den_pos (hk i) (h0.trans hvw.le) h1).ne'
    rw [div_sub_div _ _ a b]
    congr 1
    ring
  have d : ∀ i, 0 < (1 + v * (k i - 1)) * (1 + w * (k i - 1)) := fun i =>
    mul_pos (den_pos (hk i) h0 (hvw.le.trans h1)) (den_pos (hk i) (h0.trans hvw.le) h1)
  have hs : 0 < w - v := sub_pos.mpr hvw
  rw [← sub_pos]
  unfold residual
  rw [← sum_sub_distrib]
  refine sum_pos' (fun i _ => ?_) ?_
  · rw [e i]
    exact div_nonneg (mul_nonneg (mul_nonneg (hz i) (sq_nonneg _)) hs.le) (d i).le
  · obtain ⟨i, hi, hki⟩ := hne
    refine ⟨i, mem_univ i, ?_⟩
    rw [e i]
    have : 0 < (k i - 1) ^ 2 := by
      have := sub_ne_zero.mpr hki
      positivity
    exact div_pos (mul_pos (mul_pos hi this) hs) (d i)

/-- **Only one split.** -/
theorem IsSplit.share_unique {x' y' : Fin n → ℝ} (h : IsSplit z k x y v)
    (h' : IsSplit z k x' y' w) (hz : ∀ i, 0 ≤ z i) (hk : ∀ i, 0 < k i)
    (hne : ∃ i, 0 < z i ∧ k i ≠ 1) : v = w := by
  have a := h.residual_eq_zero hk
  have b := h'.residual_eq_zero hk
  rcases lt_trichotomy v w with l | l | l
  · linarith [residual_lt hz hk hne h.nonneg l h'.le_one]
  · exact l
  · linarith [residual_lt hz hk hne h'.nonneg l h.le_one]

/-- A root of the equation gives a split. -/
theorem exists_isSplit (hk : ∀ i, 0 < k i) (hz : ∑ i, z i = 1) (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (h : residual z k v = 0) : ∃ x y, IsSplit z k x y v := by
  have hd : ∀ i, 1 + v * (k i - 1) ≠ 0 := fun i => (den_pos (hk i) h0 h1).ne'
  have hdiff : ∑ i, (k i * (z i / (1 + v * (k i - 1))) - z i / (1 + v * (k i - 1))) = 0 := by
    rw [← h]
    exact sum_congr rfl fun i _ => by ring
  have hmix : ∑ i, ((1 - v) * (z i / (1 + v * (k i - 1))) +
      v * (k i * (z i / (1 + v * (k i - 1))))) = 1 := by
    refine (sum_congr rfl fun i _ => ?_).trans hz
    have e : (1 - v) * (z i / (1 + v * (k i - 1))) + v * (k i * (z i / (1 + v * (k i - 1)))) =
        z i / (1 + v * (k i - 1)) * (1 + v * (k i - 1)) := by ring
    rw [e, div_mul_cancel₀ _ (hd i)]
  rw [sum_sub_distrib] at hdiff
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hmix
  have hx : ∑ i, z i / (1 + v * (k i - 1)) = 1 := by
    rw [sub_eq_zero.mp hdiff] at hmix
    linarith
  refine ⟨fun i => z i / (1 + v * (k i - 1)), fun i => k i * (z i / (1 + v * (k i - 1))),
    fun i => ?_, fun i => rfl, hx, ?_, h0, h1⟩
  · have e : (1 - v) * (z i / (1 + v * (k i - 1))) + v * (k i * (z i / (1 + v * (k i - 1)))) =
        z i / (1 + v * (k i - 1)) * (1 + v * (k i - 1)) := by ring
    rw [e, div_mul_cancel₀ _ (hd i)]
  · rw [sub_eq_zero.mp hdiff, hx]

/-- **Fenske**: after `N` ideal stages the ratio of two substances is multiplied by `α ^ N`. -/
theorem fenske {r : ℕ → ℝ} {α : ℝ} (h : ∀ m, r (m + 1) = α * r m) (N : ℕ) :
    r N = α ^ N * r 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [h, ih, pow_succ]; ring

/-- A feed with exact data and a claimed bracket of the share of vapour. -/
structure Feed (n : ℕ) where
  /-- Fractions. -/
  z : Fin n → ℚ
  /-- Equilibrium numbers. -/
  k : Fin n → ℚ
  /-- Lower end of the bracket. -/
  lo : ℚ
  /-- Upper end of the bracket. -/
  hi : ℚ

namespace Feed

variable (c : Feed n)

/-- **Exact check**: the function changes sign across the bracket. -/
def Check : Prop :=
  (∀ i, 0 ≤ c.z i ∧ 0 < c.k i) ∧ ∑ i, c.z i = 1 ∧ 0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 1 ∧
    (∃ i, 0 < c.z i ∧ c.k i ≠ 1) ∧ 0 ≤ residual c.z c.k c.lo ∧ residual c.z c.k c.hi ≤ 0

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

theorem residual_cast (v : ℚ) :
    residual (fun i => (c.z i : ℝ)) (fun i => (c.k i : ℝ)) v = (residual c.z c.k v : ℚ) := by
  unfold residual
  push_cast
  rfl

variable {c}

/-- **Every split lies in the bracket.** -/
theorem share_mem (h : c.Check) {x y : Fin n → ℝ} {v : ℝ}
    (hs : IsSplit (fun i => (c.z i : ℝ)) (fun i => (c.k i : ℝ)) x y v) :
    (c.lo : ℝ) ≤ v ∧ v ≤ c.hi := by
  obtain ⟨hd, -, h0, hl, h1, ⟨i, hi, hki⟩, ha, hb⟩ := h
  have hz : ∀ i, (0 : ℝ) ≤ c.z i := fun i => by exact_mod_cast (hd i).1
  have hk : ∀ i, (0 : ℝ) < c.k i := fun i => by exact_mod_cast (hd i).2
  have hne : ∃ i, (0 : ℝ) < c.z i ∧ (c.k i : ℝ) ≠ 1 :=
    ⟨i, by exact_mod_cast hi, by exact_mod_cast hki⟩
  have hr := hs.residual_eq_zero hk
  have ha' : (0 : ℝ) ≤ (residual c.z c.k c.lo : ℚ) := by exact_mod_cast ha
  have hb' : ((residual c.z c.k c.hi : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hb
  rw [← residual_cast] at ha' hb'
  constructor
  · by_contra hn
    have hl1 : (c.lo : ℝ) ≤ 1 := by exact_mod_cast hl.trans h1
    linarith [residual_lt hz hk hne hs.nonneg (not_le.mp hn) hl1]
  · by_contra hn
    have hh0 : (0 : ℝ) ≤ c.hi := by exact_mod_cast h0.trans hl
    linarith [residual_lt hz hk hne hh0 (not_le.mp hn) hs.le_one]

/-- **There is a split**, and by `share_mem` it lies in the bracket. -/
theorem exists_split (h : c.Check) :
    ∃ v x y, IsSplit (fun i => (c.z i : ℝ)) (fun i => (c.k i : ℝ)) x y v := by
  obtain ⟨hd, hsum, h0, hl, h1, -, ha, hb⟩ := h
  have hk : ∀ i, (0 : ℝ) < c.k i := fun i => by exact_mod_cast (hd i).2
  have h0' : (0 : ℝ) ≤ c.lo := by exact_mod_cast h0
  have h1' : (c.hi : ℝ) ≤ 1 := by exact_mod_cast h1
  have hl' : (c.lo : ℝ) ≤ c.hi := by exact_mod_cast hl
  have hcont : ContinuousOn (residual (fun i => (c.z i : ℝ)) (fun i => (c.k i : ℝ)))
      (Set.Icc (c.lo : ℝ) c.hi) := by
    unfold residual
    fun_prop (disch := intro v hv; exact (den_pos (hk _) (h0'.trans hv.1) (hv.2.trans h1')).ne')
  have hm : (0 : ℝ) ∈ Set.Icc (residual (fun i => (c.z i : ℝ)) (fun i => (c.k i : ℝ)) c.hi)
      (residual (fun i => (c.z i : ℝ)) (fun i => (c.k i : ℝ)) c.lo) := by
    rw [residual_cast, residual_cast]
    exact ⟨by exact_mod_cast hb, by exact_mod_cast ha⟩
  obtain ⟨v, hv, hr⟩ := intermediate_value_Icc' hl' hcont hm
  obtain ⟨x, y, hs⟩ := exists_isSplit hk (by exact_mod_cast hsum) (h0'.trans hv.1)
    (hv.2.trans h1') hr
  exact ⟨v, x, y, hs⟩

end Feed

end Flash

end Englib
