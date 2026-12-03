/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Chemical equilibrium

## Main definitions

* `Equilibrium.amount`: amounts along a reaction; `Equilibrium.residual`: zero at equilibrium.
* `Equilibrium.Bracket`, `Equilibrium.Bracket.Check`: exact check.

## Main statements

* `Equilibrium.residual_mono`: products grow and reactants fall.
* `Equilibrium.Bracket.mem`: **every equilibrium lies in the bracket**; `exists_eq`: there is one.

## Implementation notes

One reaction, ideal mixture, constant volume and temperature: the law of mass action with an
equilibrium constant given as an input. Species are either reactants or products.

## Tags

equilibrium, mass action, extent of reaction
-/

open Finset

namespace Englib

namespace Equilibrium

variable {K : Type} [Field K] {n : ℕ}

/-- Concentrations at the extent `x`: start `s`, reactants `-u` and products `v` per reaction. -/
def amount (s : Fin n → K) (u v : Fin n → ℕ) (x : K) (i : Fin n) : K := s i + (v i - u i) * x

/-- Products minus `k` times reactants, with their powers. -/
def residual (s : Fin n → K) (u v : Fin n → ℕ) (k x : K) : K :=
  ∏ i, amount s u v x i ^ v i - k * ∏ i, amount s u v x i ^ u i

/-- **Products grow and reactants fall** along the reaction. -/
theorem residual_mono [LinearOrder K] [IsStrictOrderedRing K] {s : Fin n → K} {u v : Fin n → ℕ}
    {k x y : K} (hk : 0 ≤ k) (huv : ∀ i, u i = 0 ∨ v i = 0) (hxy : x ≤ y)
    (hx : ∀ i, 0 ≤ amount s u v x i) (hy : ∀ i, 0 ≤ amount s u v y i) :
    residual s u v k x ≤ residual s u v k y := by
  have a : ∏ i, amount s u v x i ^ v i ≤ ∏ i, amount s u v y i ^ v i := by
    refine prod_le_prod₀ (fun i _ => pow_nonneg (hx i) _) fun i _ => ?_
    rcases huv i with h | h
    · refine pow_le_pow_left₀ (hx i) ?_ _
      have : (0 : K) ≤ v i := Nat.cast_nonneg _
      simp only [amount, h, Nat.cast_zero, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hxy this]
    · simp [h]
  have b : ∏ i, amount s u v y i ^ u i ≤ ∏ i, amount s u v x i ^ u i := by
    refine prod_le_prod₀ (fun i _ => pow_nonneg (hy i) _) fun i _ => ?_
    rcases huv i with h | h
    · simp [h]
    · refine pow_le_pow_left₀ (hy i) ?_ _
      have : (0 : K) ≤ u i := Nat.cast_nonneg _
      simp only [amount, h, Nat.cast_zero, zero_sub, neg_mul]
      linarith [mul_le_mul_of_nonneg_left hxy this]
  have := mul_le_mul_of_nonneg_left b hk
  unfold residual
  linarith

/-- Claim: the extent at equilibrium lies between `lo` and `hi`. -/
structure Bracket (n : ℕ) where
  /-- Concentrations at the start. -/
  start : Fin n → ℚ
  /-- Number of each reactant. -/
  reactant : Fin n → ℕ
  /-- Number of each product. -/
  product : Fin n → ℕ
  /-- Equilibrium constant. -/
  constant : ℚ
  /-- Lowest extent. -/
  lo : ℚ
  /-- Highest extent. -/
  hi : ℚ

namespace Bracket

variable (c : Bracket n)

/-- The inputs are in their meaning. -/
def Sound : Prop :=
  0 < c.constant ∧ c.lo ≤ c.hi ∧ (∀ i, c.reactant i = 0 ∨ c.product i = 0) ∧
    (∀ i, 0 ≤ amount c.start c.reactant c.product c.lo i) ∧
    ∀ i, 0 ≤ amount c.start c.reactant c.product c.hi i

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ residual c.start c.reactant c.product c.constant c.lo < 0 ∧
    0 < residual c.start c.reactant c.product c.constant c.hi

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

/-- Real concentrations at the start. -/
def startReal (i : Fin n) : ℝ := c.start i

variable {c}

/-- The residual is the same number in the rational and real numbers. -/
theorem cast_residual (x : ℚ) :
    ((residual c.start c.reactant c.product c.constant x : ℚ) : ℝ) =
      residual c.startReal c.reactant c.product c.constant x := by
  simp [residual, amount, startReal]

/-- Amounts are the same numbers. -/
theorem cast_amount (x : ℚ) (i : Fin n) :
    ((amount c.start c.reactant c.product x i : ℚ) : ℝ) =
      amount c.startReal c.reactant c.product x i := by
  simp [amount, startReal]

/-- **Every equilibrium lies in the bracket.** -/
theorem mem (h : c.Check) {x : ℝ}
    (hx : ∀ i, 0 ≤ amount c.startReal c.reactant c.product x i)
    (he : residual c.startReal c.reactant c.product c.constant x = 0) : c.lo ≤ x ∧ x ≤ c.hi := by
  obtain ⟨⟨k0, -, huv, hl, hh⟩, a, b⟩ := h
  have k0' : (0 : ℝ) ≤ c.constant := by exact_mod_cast k0.le
  have a' : residual c.startReal c.reactant c.product c.constant (c.lo : ℝ) < 0 := by
    rw [← cast_residual]
    exact_mod_cast a
  have b' : 0 < residual c.startReal c.reactant c.product c.constant (c.hi : ℝ) := by
    rw [← cast_residual]
    exact_mod_cast b
  have hl' (i : Fin n) : 0 ≤ amount c.startReal c.reactant c.product (c.lo : ℝ) i := by
    rw [← cast_amount]
    exact_mod_cast hl i
  have hh' (i : Fin n) : 0 ≤ amount c.startReal c.reactant c.product (c.hi : ℝ) i := by
    rw [← cast_amount]
    exact_mod_cast hh i
  constructor
  · by_contra hn
    linarith [residual_mono k0' huv (not_le.mp hn).le hx hl']
  · by_contra hn
    linarith [residual_mono k0' huv (not_le.mp hn).le hh' hx]

/-- **There is an equilibrium** in the bracket. -/
theorem exists_eq (h : c.Check) : ∃ x : ℝ, c.lo ≤ x ∧ x ≤ c.hi ∧
    residual c.startReal c.reactant c.product c.constant x = 0 := by
  obtain ⟨⟨-, hlh, -⟩, a, b⟩ := h
  have a' : residual c.startReal c.reactant c.product c.constant (c.lo : ℝ) < 0 := by
    rw [← cast_residual]
    exact_mod_cast a
  have b' : 0 < residual c.startReal c.reactant c.product c.constant (c.hi : ℝ) := by
    rw [← cast_residual]
    exact_mod_cast b
  have hc : Continuous fun x : ℝ => residual c.startReal c.reactant c.product c.constant x := by
    unfold residual amount
    fun_prop
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by exact_mod_cast hlh : (c.lo : ℝ) ≤ c.hi)
    hc.continuousOn ⟨a'.le, b'.le⟩
  exact ⟨x, hx.1, hx.2, he⟩

end Bracket

end Equilibrium

end Englib
