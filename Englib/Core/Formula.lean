/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Interval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor

/-!
# Formulas with uncertain inputs

A small language of formulas: inputs, rational constants, `+`, `−`, `×`, `÷`, whole powers and
square roots. Each formula has an exact real value (`Formula.eval`) and an interval enclosure
(`Formula.enclose`) with rational ends, computed from an interval for each input. The enclosure
contains the value for every choice of real inputs in their intervals.

This turns any design formula into a robust check: if the enclosure lies within the limits, the
formula lies within the limits for every input value in the ranges (a strength between its low
and high value, a load between its bounds, a dimension within its tolerance).

## Main definitions

* `Formula`: the syntax.
* `Formula.eval x f`: exact real value for the inputs `x`.
* `Formula.enclose box f`: an interval, or `none` when a divisor interval contains 0, a square
  root has a negative argument, or an input is missing.
* `Formula.toR I`: the same interval seen in `ℝ`.

## Main statements

* `Formula.mem_enclose`: **every value lies in the enclosure**.
* `Formula.le_of_enclose`, `Formula.ge_of_enclose`: so the bounds of the enclosure bound every
  value.

## Implementation notes

The ends are fractions, so the enclosure is computed exactly. For a square root, the ends are
fractions within `10⁻⁹` of the true roots, checked by squaring them. The enclosure can be wider
than the true range when an input appears several times (the dependency problem). A check that
fails can then be split into smaller ranges, each with its own certificate.

## Tags

interval arithmetic, robust design, tolerance, uncertainty, formula
-/

namespace Englib

/-- Formulas over numbered inputs. -/
inductive Formula where
  /-- Input number `i`. -/
  | var (i : ℕ)
  /-- A rational constant. -/
  | const (q : ℚ)
  /-- Sum. -/
  | add (a b : Formula)
  /-- Difference. -/
  | sub (a b : Formula)
  /-- Product. -/
  | mul (a b : Formula)
  /-- Quotient. -/
  | div (a b : Formula)
  /-- Opposite. -/
  | neg (a : Formula)
  /-- Whole power. -/
  | pow (a : Formula) (n : ℕ)
  /-- Square root. -/
  | sqrt (a : Formula)
  deriving Repr, Inhabited

namespace Formula

/-- Exact real value of a formula for the inputs `x`. -/
noncomputable def eval (x : ℕ → ℝ) : Formula → ℝ
  | var i => x i
  | const q => q
  | add a b => eval x a + eval x b
  | sub a b => eval x a - eval x b
  | mul a b => eval x a * eval x b
  | div a b => eval x a / eval x b
  | neg a => -eval x a
  | pow a n => eval x a ^ n
  | sqrt a => Real.sqrt (eval x a)

/-- A rational interval seen in `ℝ`. -/
def toR (I : Interval ℚ) : Interval ℝ := ⟨I.lo, I.hi⟩

/-- A rational number at most `√a` (`10⁻⁹` below, for `a ≥ 0`). -/
def sqrtLo (a : ℚ) : ℚ := (Nat.sqrt ⌊a * 10 ^ 18⌋.toNat : ℚ) / 10 ^ 9

/-- A rational number at least `√b` (`10⁻⁹` above). -/
def sqrtHi (b : ℚ) : ℚ := (Nat.sqrt ⌈b * 10 ^ 18⌉.toNat + 1 : ℚ) / 10 ^ 9

/-- Interval of a square root, checked by squaring the ends. -/
def sqrtI (I : Interval ℚ) : Option (Interval ℚ) :=
  if 0 ≤ I.lo ∧ 0 ≤ sqrtLo I.lo ∧ sqrtLo I.lo ^ 2 ≤ I.lo ∧ 0 ≤ sqrtHi I.hi ∧
      I.hi ≤ sqrtHi I.hi ^ 2 then some ⟨sqrtLo I.lo, sqrtHi I.hi⟩
  else none

/-- Interval of a power, by repeated products. -/
def powI (I : Interval ℚ) : ℕ → Interval ℚ
  | 0 => Interval.const 1
  | n + 1 => Interval.mul (powI I n) I

/-- Interval of a quotient: needs a divisor interval that lies on one side of 0. -/
def divI (I J : Interval ℚ) : Option (Interval ℚ) :=
  if 0 < J.lo then some (Interval.div I J)
  else if J.hi < 0 then some (Interval.neg (Interval.div I (Interval.neg J)))
  else none

/-- Interval enclosure of a formula, from one interval per input. -/
def enclose (box : Array (Interval ℚ)) : Formula → Option (Interval ℚ)
  | var i => box[i]?
  | const q => some (Interval.const q)
  | add a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.add I J)
    | _, _ => none
  | sub a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.sub I J)
    | _, _ => none
  | mul a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.mul I J)
    | _, _ => none
  | div a b =>
    match enclose box a, enclose box b with
    | some I, some J => divI I J
    | _, _ => none
  | neg a =>
    match enclose box a with
    | some I => some (Interval.neg I)
    | none => none
  | pow a n =>
    match enclose box a with
    | some I => some (powI I n)
    | none => none
  | sqrt a =>
    match enclose box a with
    | some I => sqrtI I
    | none => none

/-- The inputs `x` lie in the box. -/
def InBox (box : Array (Interval ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ i (h : i < box.size), Interval.Mem (x i) (toR box[i])

lemma toR_add (I J : Interval ℚ) : toR (Interval.add I J) = Interval.add (toR I) (toR J) := by
  simp [toR, Interval.add]

lemma toR_sub (I J : Interval ℚ) : toR (Interval.sub I J) = Interval.sub (toR I) (toR J) := by
  simp [toR, Interval.sub]

lemma toR_neg (I : Interval ℚ) : toR (Interval.neg I) = Interval.neg (toR I) := by
  simp [toR, Interval.neg]

lemma toR_mul (I J : Interval ℚ) : toR (Interval.mul I J) = Interval.mul (toR I) (toR J) := by
  simp [toR, Interval.mul]

lemma toR_div (I J : Interval ℚ) : toR (Interval.div I J) = Interval.div (toR I) (toR J) := by
  simp [toR, Interval.div, Interval.mul, Interval.inv]

lemma toR_const (q : ℚ) : toR (Interval.const q) = Interval.const (q : ℝ) := by
  simp [toR, Interval.const]

/-- Powers stay in the power interval. -/
lemma mem_powI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) (n : ℕ) :
    Interval.Mem (y ^ n) (toR (powI I n)) := by
  induction n with
  | zero =>
    rw [pow_zero, powI, toR_const, Rat.cast_one]
    exact Interval.mem_const 1
  | succ n ih => rw [pow_succ, powI, toR_mul]; exact Interval.mem_mul ih hy

/-- Quotients stay in the quotient interval. -/
lemma mem_divI {x y : ℝ} {I J K : Interval ℚ} (hx : Interval.Mem x (toR I))
    (hy : Interval.Mem y (toR J)) (h : divI I J = some K) : Interval.Mem (x / y) (toR K) := by
  unfold divI at h
  split_ifs at h with h1 h2
  · cases h
    rw [toR_div]
    exact Interval.mem_div (by change (0 : ℝ) < (J.lo : ℝ); exact_mod_cast h1) hx hy
  · cases h
    rw [toR_neg, toR_div, toR_neg]
    have hn : Interval.Mem (-y) (Interval.neg (toR J)) := Interval.mem_neg hy
    have hpos : (0 : ℝ) < (Interval.neg (toR J)).lo := by
      change (0 : ℝ) < -(J.hi : ℝ)
      have : (J.hi : ℝ) < 0 := by exact_mod_cast h2
      linarith
    have := Interval.mem_neg (Interval.mem_div hpos hx hn)
    rwa [div_neg, neg_neg] at this

/-- Square roots stay in the square root interval. -/
lemma mem_sqrtI {y : ℝ} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : sqrtI I = some K) : Interval.Mem (Real.sqrt y) (toR K) := by
  unfold sqrtI at h
  split_ifs at h with hc
  cases h
  obtain ⟨h0, hl0, hl, hh0, hh⟩ := hc
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hhi : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  have hy0 : (0 : ℝ) ≤ y := le_trans (by exact_mod_cast h0) hlo
  constructor
  · change ((sqrtLo I.lo : ℚ) : ℝ) ≤ Real.sqrt y
    rw [Real.le_sqrt (by exact_mod_cast hl0) hy0]
    exact le_trans (by exact_mod_cast hl) hlo
  · change Real.sqrt y ≤ ((sqrtHi I.hi : ℚ) : ℝ)
    rw [Real.sqrt_le_left (by exact_mod_cast hh0)]
    exact le_trans hhi (by exact_mod_cast hh)

/-- **Every value lies in the enclosure.** -/
theorem mem_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box f = some I → Interval.Mem (eval x f) (toR I)
  | var i, I, h => by
    simp only [enclose] at h
    rcases Array.getElem?_eq_some_iff.mp h with ⟨hi, rfl⟩
    exact hx i hi
  | const q, I, h => by
    simp only [enclose, Option.some.injEq] at h
    subst h
    rw [toR_const]
    exact Interval.mem_const _
  | add a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_add]
    exact Interval.mem_add (mem_enclose hx a ha) (mem_enclose hx b hb)
  | sub a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_sub]
    exact Interval.mem_sub (mem_enclose hx a ha) (mem_enclose hx b hb)
  | mul a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_mul]
    exact Interval.mem_mul (mem_enclose hx a ha) (mem_enclose hx b hb)
  | div a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact mem_divI (mem_enclose hx a ha) (mem_enclose hx b hb) h
  | neg a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_neg]
    exact Interval.mem_neg (mem_enclose hx a ha)
  | pow a n, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_powI (mem_enclose hx a ha) n
  | sqrt a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_sqrtI (mem_enclose hx a ha) h

/-- **The upper end of the enclosure bounds every value.** -/
theorem le_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : I.hi ≤ c) : eval x f ≤ c :=
  (mem_enclose hx f h).2.trans (by simp only [toR]; exact_mod_cast hc)

/-- The lower end of the enclosure bounds every value from below. -/
theorem ge_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : c ≤ I.lo) : (c : ℝ) ≤ eval x f :=
  (by exact_mod_cast hc : (c : ℝ) ≤ I.lo).trans (mem_enclose hx f h).1

end Formula

end Englib
