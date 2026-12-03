/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Validity
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fatigue of metals

Repeated loads can break a part that a single load would not.

## Main definitions

* `Fatigue.Curve`: life `C / S ^ m` at the stress range `S`, from tests.
* `Fatigue.damage`: sum of cycles over lives (Palmgren-Miner).
* `Fatigue.Check`: the damage is within a limit, **and every stress is between two tests**.

## Main statements

* `Fatigue.Curve.life_anti`: more stress, shorter life.
* `Fatigue.damage_eq`: exact form of the damage.
* `Fatigue.damage_le_of_check`, `Fatigue.not_check_of_not_inHull`.
* `Fatigue.repeats`: how many times the same history may be repeated.

## Implementation notes

The order of the loads does not matter in this rule, but it can in reality: the rule and the
curve are evidence. Corrosion, welds and mean stress must be in the tests that give the curve.

## Tags

fatigue, Basquin, Palmgren-Miner, range of validity
-/

namespace Englib

namespace Fatigue

/-- Test curve: life `C / S ^ m`. -/
structure Curve where
  /-- Constant. -/
  C : ℚ
  /-- Slope. -/
  m : ℕ

/-- Number of cycles that the stress range `S` allows. -/
def Curve.life (c : Curve) (S : ℚ) : ℚ := c.C / S ^ c.m

/-- **More stress, shorter life.** -/
theorem Curve.life_anti {c : Curve} (hC : 0 ≤ c.C) {S T : ℚ} (hS : 0 < S) (h : S ≤ T) :
    c.life T ≤ c.life S :=
  div_le_div_of_nonneg_left hC (pow_pos hS _) (pow_le_pow_left₀ hS.le h _)

/-- Damage of a history of `(stress range, cycles)`. -/
def damage (c : Curve) (history : List (ℚ × ℚ)) : ℚ :=
  (history.map fun x => x.2 / c.life x.1).sum

/-- Exact form of the damage. -/
theorem damage_eq (c : Curve) (history : List (ℚ × ℚ)) :
    damage c history = (history.map fun x => x.2 * x.1 ^ c.m).sum / c.C := by
  unfold damage Curve.life
  simp only [div_div_eq_mul_div]
  induction history with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

/-- Damage of two histories, one after the other. -/
theorem damage_append (c : Curve) (a b : List (ℚ × ℚ)) :
    damage c (a ++ b) = damage c a + damage c b := by
  simp [damage]

/-- The order of the loads does not matter in this rule. -/
theorem damage_comm (c : Curve) (a b : List (ℚ × ℚ)) : damage c (a ++ b) = damage c (b ++ a) := by
  rw [damage_append, damage_append, add_comm]

/-- **Exact check**: every stress in the range of the tests, and damage within the limit. -/
def Check (c : Curve) (tests : List Validity.Point) (others : Validity.Point)
    (history : List (ℚ × ℚ)) (limit : ℚ) : Prop :=
  (0 < c.C ∧ history ≠ []) ∧
  (∀ x ∈ history, 0 < x.1 ∧ 0 ≤ x.2 ∧ Validity.InHull tests (("stress", x.1) :: others)) ∧
  damage c history ≤ limit

instance decidableCheck (c : Curve) (tests : List Validity.Point) (others : Validity.Point)
    (history : List (ℚ × ℚ)) (limit : ℚ) : Decidable (Check c tests others history limit) := by
  unfold Check; infer_instance

variable {c : Curve} {tests : List Validity.Point} {others : Validity.Point}
  {history : List (ℚ × ℚ)} {limit : ℚ}

/-- The checked damage, in exact form. -/
theorem damage_le_of_check (h : Check c tests others history limit) :
    (history.map fun x => x.2 * x.1 ^ c.m).sum ≤ limit * c.C := by
  have := h.2.2
  rwa [damage_eq, div_le_iff₀ h.1.1] at this

/-- **A stress outside the tests: refused.** -/
theorem not_check_of_not_inHull {x : ℚ × ℚ} (hx : x ∈ history)
    (h : ¬ Validity.InHull tests (("stress", x.1) :: others)) :
    ¬ Check c tests others history limit := fun hc => h (hc.2.1 x hx).2.2

/-- The history may be repeated `k` times if `k` times its damage is within the limit. -/
theorem repeats (c : Curve) (history : List (ℚ × ℚ)) (k : ℕ) :
    damage c (List.replicate k history).flatten = k * damage c history := by
  induction k with
  | zero => simp [damage]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, damage_append, ih]
    push_cast
    ring

end Fatigue

end Englib
