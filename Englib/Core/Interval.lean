/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Interval arithmetic

Real inputs are never exact: a steel strength, a soil friction angle, a measured length all come
with a range. Interval arithmetic carries ranges through a formula: if each input lies in its
interval, the result lies in the computed interval. A check that holds for the whole result
interval then holds for every value of the inputs.

## Main definitions

* `Interval F`: a pair `lo`, `hi`; `Interval.Mem x I`: `lo ≤ x ≤ hi`.
* `Interval.add`, `Interval.neg`, `Interval.sub`, `Interval.mul`, `Interval.inv`,
  `Interval.div`, `Interval.const`.

## Main statements

* `Interval.mem_add`, `mem_neg`, `mem_sub`, `mem_mul`, `mem_inv`, `mem_div`: **each operation keeps
  the value inside the result**.
* `Interval.le_of_mem`: a bound on the result interval bounds every value.

## Implementation notes

Exact endpoints (any ordered field), so no rounding is needed. The result can be wider than the
true range when an input appears more than once in a formula (the dependency problem): the bound
stays safe, only less sharp. `inv` needs an interval that does not contain 0.

## Tags

interval arithmetic, uncertainty, tolerance, enclosure
-/

namespace Englib

/-- A closed interval `[lo, hi]` (it is empty when `hi < lo`). -/
structure Interval (F : Type*) where
  /-- Lower end. -/
  lo : F
  /-- Upper end. -/
  hi : F
  deriving Repr

namespace Interval

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `x` lies in `I`. -/
def Mem (x : F) (I : Interval F) : Prop := I.lo ≤ x ∧ x ≤ I.hi

instance (x : F) (I : Interval F) : Decidable (Mem x I) := by
  unfold Mem
  infer_instance

/-- The interval `[c, c]`. -/
def const (c : F) : Interval F := ⟨c, c⟩

/-- Sum `[a + c, b + d]`. -/
def add (I J : Interval F) : Interval F := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Negation `[−b, −a]`. -/
def neg (I : Interval F) : Interval F := ⟨-I.hi, -I.lo⟩

/-- Difference `[a − d, b − c]`. -/
def sub (I J : Interval F) : Interval F := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Product: from the smallest to the largest of the four products of ends. -/
def mul (I J : Interval F) : Interval F :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
    max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

/-- Reciprocal `[1 / b, 1 / a]` (for an interval of positive numbers). -/
def inv (I : Interval F) : Interval F := ⟨1 / I.hi, 1 / I.lo⟩

/-- Quotient `I × (1 / J)`. -/
def div (I J : Interval F) : Interval F := mul I (inv J)

omit [Field F] [IsStrictOrderedRing F] in
/-- A constant lies in its interval. -/
theorem mem_const (c : F) : Mem c (const c) := ⟨le_rfl, le_rfl⟩

/-- **Sum.** -/
theorem mem_add {x y : F} {I J : Interval F} (hx : Mem x I) (hy : Mem y J) :
    Mem (x + y) (add I J) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- **Negation.** -/
theorem mem_neg {x : F} {I : Interval F} (hx : Mem x I) : Mem (-x) (neg I) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

/-- **Difference.** -/
theorem mem_sub {x y : F} {I J : Interval F} (hx : Mem x I) (hy : Mem y J) :
    Mem (x - y) (sub I J) :=
  ⟨by have := hx.1; have := hy.2; unfold sub; dsimp only; linarith,
    by have := hx.2; have := hy.1; unfold sub; dsimp only; linarith⟩

/-- `x y` lies between `a y` and `b y` when `x ∈ [a, b]`. -/
lemma mul_right_mem {x a b : F} (hx : a ≤ x ∧ x ≤ b) (y : F) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy),
      le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy),
      le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy)⟩

/-- `a y` lies between `a c` and `a d` when `y ∈ [c, d]`. -/
lemma mul_left_mem (a : F) {y c d : F} (hy : c ≤ y ∧ y ≤ d) :
    min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
  have := mul_right_mem hy a
  simp only [mul_comm a] at this ⊢
  exact this

/-- **Product.** -/
theorem mem_mul {x y : F} {I J : Interval F} (hx : Mem x I) (hy : Mem y J) :
    Mem (x * y) (mul I J) := by
  obtain ⟨l, u⟩ := mul_right_mem hx y
  obtain ⟨la, ua⟩ := mul_left_mem I.lo hy
  obtain ⟨lb, ub⟩ := mul_left_mem I.hi hy
  exact ⟨(min_le_min la lb).trans l, u.trans (max_le_max ua ub)⟩

/-- **Reciprocal**, for an interval of positive numbers. -/
theorem mem_inv {x : F} {I : Interval F} (hpos : 0 < I.lo) (hx : Mem x I) :
    Mem (1 / x) (inv I) :=
  ⟨one_div_le_one_div_of_le (hpos.trans_le hx.1) hx.2, one_div_le_one_div_of_le hpos hx.1⟩

/-- **Quotient**, for a divisor interval of positive numbers. -/
theorem mem_div {x y : F} {I J : Interval F} (hpos : 0 < J.lo) (hx : Mem x I) (hy : Mem y J) :
    Mem (x / y) (div I J) := by
  rw [div_eq_mul_one_div]
  exact mem_mul hx (mem_inv hpos hy)

omit [Field F] [IsStrictOrderedRing F] in
/-- A bound on the result interval bounds every value in it. -/
theorem le_of_mem {x c : F} {I : Interval F} (hx : Mem x I) (h : I.hi ≤ c) : x ≤ c :=
  hx.2.trans h

end Interval

end Englib
