/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buildings shaken sideways

## Main definitions

* `Seismic.Balanced`: balance of the floors of a building pushed sideways.
* `Seismic.Building`, `Seismic.Building.Check`: exact check.
* `Seismic.IsShaken`: one mass on a spring, on a moving ground.

## Main statements

* `Seismic.Balanced.shear_eq`: a storey carries all the forces above it.
* `Seismic.Building.ok`: what the check proves.
* `Seismic.IsShaken.le`: **bound of the sway** for a known duration and largest acceleration.
* `Seismic.srss_le`: combining modes by squares gives at most their sum.

## Implementation notes

The side forces are given: **no seismic standard is checked**. Elastic, no second-order effects.

## Tags

earthquake, storey, drift
-/

open Finset

namespace Englib

namespace Seismic

/-- Storey forces `V` of `n` floors (0 is the lowest), with side forces `F`. -/
structure Balanced {K : Type} [Field K] (n : ℕ) (F V : ℕ → K) : Prop where
  /-- Balance of a floor. -/
  floor : ∀ i < n, V i = F i + V (i + 1)
  /-- Nothing above the roof. -/
  roof : V n = 0

/-- **A storey carries all the forces above it.** -/
theorem Balanced.shear_eq {K : Type} [Field K] {n : ℕ} {F V : ℕ → K} (h : Balanced n F V) {i : ℕ}
    (hi : i ≤ n) : V i = ∑ j ∈ Ico i n, F j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k generalizing i with
  | zero => simpa using h.roof
  | succ k ih =>
    rw [h.floor i (by omega), sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
    have e : i + 1 + k = i + (k + 1) := by omega
    have := ih (i := i + 1) (by rw [e]; exact h) (by omega)
    rwa [e] at this

/-- Building pushed sideways. -/
structure Building where
  /-- Number of floors. -/
  floors : ℕ
  /-- Side force on each floor. -/
  force : ℕ → ℚ
  /-- Side stiffness of each storey. -/
  stiffness : ℕ → ℚ
  /-- Side strength of each storey. -/
  strength : ℕ → ℚ
  /-- Largest allowed drift of each storey. -/
  drift : ℕ → ℚ

namespace Building

variable (b : Building)

/-- Force in a storey. -/
def shear (i : ℕ) : ℚ := ∑ j ∈ Ico i b.floors, b.force j

/-- **Exact check.** -/
def Check : Prop :=
  ∀ i < b.floors, 0 < b.stiffness i ∧ |b.shear i| ≤ b.strength i ∧
    |b.shear i| ≤ b.stiffness i * b.drift i

instance decidableCheck : Decidable b.Check := by unfold Check; infer_instance

variable {b}

/-- **No storey is overloaded nor drifts too much.** -/
theorem ok (h : b.Check) {V d : ℕ → ℝ} (hV : Balanced b.floors (fun i => (b.force i : ℝ)) V)
    (hd : ∀ i < b.floors, V i = b.stiffness i * d i) {i : ℕ} (hi : i < b.floors) :
    |V i| ≤ b.strength i ∧ |d i| ≤ b.drift i := by
  obtain ⟨hk, hs, hr⟩ := h i hi
  have hk' : (0 : ℝ) < b.stiffness i := by exact_mod_cast hk
  have e : V i = (b.shear i : ℚ) := by
    rw [hV.shear_eq hi.le, shear]
    push_cast
    rfl
  constructor
  · rw [e]
    exact_mod_cast hs
  · have : (b.stiffness i : ℝ) * |d i| ≤ b.stiffness i * b.drift i := by
      rw [← abs_of_pos hk', ← abs_mul, ← hd i hi, e, abs_of_pos hk']
      exact_mod_cast hr
    exact le_of_mul_le_mul_left this hk'

end Building

/-- Sway `u` and its speed `v` of a mass with frequency `w` and damping `c`, when the ground has the
acceleration `a`. -/
structure IsShaken (w c : ℝ) (a u v : ℝ → ℝ) : Prop where
  /-- Speed. -/
  speed : ∀ t, HasDerivAt u (v t) t
  /-- Newton's law, relative to the ground. -/
  newton : ∀ t, HasDerivAt v (-(c * v t) - w ^ 2 * u t - a t) t

/-- **Bound of the sway**: from rest, with ground acceleration at most `A`. It grows with the
duration `t`, so it is only useful for short shocks. -/
theorem IsShaken.le {w c A : ℝ} {a u v : ℝ → ℝ} (h : IsShaken w c a u v) (hc : 0 ≤ c)
    (ha : ∀ t, |a t| ≤ A) (hu : u 0 = 0) (hv : v 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    |w * u t| ≤ A * t := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let E : ℝ → ℝ := fun t => v t ^ 2 + (w * u t) ^ 2 + δ ^ 2
  have hE (t : ℝ) : 0 < E t := by positivity
  have hd (t : ℝ) : HasDerivAt E (2 * v t * (-(c * v t) - a t)) t := by
    have e := (((h.newton t).fun_pow 2).fun_add (((h.speed t).const_mul w).fun_pow 2)).add_const
      (δ ^ 2)
    convert e using 1
    simp
    ring
  have hg (t : ℝ) : HasDerivAt (fun t => √(E t) - A * t)
      (2 * v t * (-(c * v t) - a t) / (2 * √(E t)) - A) t := by
    simpa using ((hd t).sqrt (hE t).ne').fun_sub ((hasDerivAt_id' t).const_mul A)
  have hs (t : ℝ) : 0 < √(E t) := Real.sqrt_pos.mpr (hE t)
  have hvE (t : ℝ) : |v t| ≤ √(E t) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp only [E]; nlinarith [sq_nonneg (w * u t), sq_nonneg δ])
  have anti : Antitone fun t => √(E t) - A * t := by
    refine antitone_of_deriv_nonpos (fun t => (hg t).differentiableAt) fun t => ?_
    rw [(hg t).deriv, sub_nonpos, div_le_iff₀ (by linarith [hs t])]
    have h1 : v t * -(a t) ≤ |v t| * A :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (ha t) (abs_nonneg _))
    have h2 : |v t| * A ≤ √(E t) * A :=
      mul_le_mul_of_nonneg_right (hvE t) ((abs_nonneg _).trans (ha t))
    nlinarith [mul_nonneg hc (sq_nonneg (v t))]
  have h0 := anti ht
  have e0 : √(E 0) = δ := by
    simp only [E, hu, hv]
    rw [show (0 : ℝ) ^ 2 + (w * 0) ^ 2 + δ ^ 2 = δ ^ 2 by ring, Real.sqrt_sq hδ.le]
  simp only [e0, mul_zero, sub_zero] at h0
  have h1 : |w * u t| ≤ √(E t) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp only [E]; nlinarith [sq_nonneg (v t), sq_nonneg δ])
  linarith

/-- **Square root of the sum of squares**: combining modes this way gives at most their sum. It is
an estimate, so this theorem does not say that it is cautious. -/
theorem srss_le {ι : Type} [Fintype ι] (r : ι → ℝ) : √(∑ i, r i ^ 2) ≤ ∑ i, |r i| := by
  rw [Real.sqrt_le_left (sum_nonneg fun i _ => abs_nonneg _)]
  have : ∑ i, r i ^ 2 = ∑ i, |r i| ^ 2 := sum_congr rfl fun i _ => (sq_abs _).symm
  rw [this]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

end Seismic

end Englib
