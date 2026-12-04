/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Interval
import Mathlib.Algebra.Order.Field.Rat

/-!
# Formulas with uncertain inputs

A small language of formulas: inputs, rational constants, `+`, `−`, `×`, `÷` and whole powers.
Each formula has an exact value (`Formula.eval`) and an interval enclosure (`Formula.enclose`)
computed from an interval for each input. The enclosure contains the value for every choice of
inputs in their intervals.

This turns any design formula into a robust check: if the enclosure lies within the limits, the
formula lies within the limits for every input value in the ranges (a strength between its low
and high value, a load between its bounds, a dimension within its tolerance).

## Main definitions

* `Formula`: the syntax.
* `Formula.eval x f`: exact value for the inputs `x`.
* `Formula.enclose box f`: an interval, or `none` when a divisor interval contains 0 or an input
  is missing.

## Main statements

* `Formula.mem_enclose`: **every value lies in the enclosure**.
* `Formula.le_of_enclose`, `Formula.ge_of_enclose`: so the bounds of the enclosure bound every
  value.

## Implementation notes

Over `ℚ`, so the enclosure is computed exactly. It can be wider than the true range when an input
appears several times (the dependency problem); a check that fails can be split into smaller
ranges, each with its own certificate.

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
  deriving Repr, Inhabited

namespace Formula

/-- Exact value of a formula for the inputs `x`. -/
def eval (x : ℕ → ℚ) : Formula → ℚ
  | var i => x i
  | const q => q
  | add a b => eval x a + eval x b
  | sub a b => eval x a - eval x b
  | mul a b => eval x a * eval x b
  | div a b => eval x a / eval x b
  | neg a => -eval x a
  | pow a n => eval x a ^ n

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

/-- The inputs `x` lie in the box. -/
def InBox (box : Array (Interval ℚ)) (x : ℕ → ℚ) : Prop :=
  ∀ i (h : i < box.size), Interval.Mem (x i) box[i]

/-- Powers stay in the power interval. -/
lemma mem_powI {y : ℚ} {I : Interval ℚ} (hy : Interval.Mem y I) (n : ℕ) :
    Interval.Mem (y ^ n) (powI I n) := by
  induction n with
  | zero => rw [pow_zero]; exact Interval.mem_const 1
  | succ n ih => rw [pow_succ]; exact Interval.mem_mul ih hy

/-- Quotients stay in the quotient interval. -/
lemma mem_divI {x y : ℚ} {I J K : Interval ℚ} (hx : Interval.Mem x I) (hy : Interval.Mem y J)
    (h : divI I J = some K) : Interval.Mem (x / y) K := by
  unfold divI at h
  split_ifs at h with h1 h2
  · cases h
    exact Interval.mem_div h1 hx hy
  · cases h
    have hn : Interval.Mem (-y) (Interval.neg J) := Interval.mem_neg hy
    have hpos : 0 < (Interval.neg J).lo := by
      change 0 < -J.hi
      linarith
    have := Interval.mem_neg (Interval.mem_div hpos hx hn)
    rwa [div_neg, neg_neg] at this

/-- **Every value lies in the enclosure.** -/
theorem mem_enclose {box : Array (Interval ℚ)} {x : ℕ → ℚ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box f = some I → Interval.Mem (eval x f) I
  | var i, I, h => by
    simp only [enclose] at h
    rcases Array.getElem?_eq_some_iff.mp h with ⟨hi, rfl⟩
    exact hx i hi
  | const q, I, h => by
    simp only [enclose, Option.some.injEq] at h
    subst h
    exact Interval.mem_const q
  | add a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact Interval.mem_add (mem_enclose hx a ha) (mem_enclose hx b hb)
  | sub a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact Interval.mem_sub (mem_enclose hx a ha) (mem_enclose hx b hb)
  | mul a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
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
    exact Interval.mem_neg (mem_enclose hx a ha)
  | pow a n, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_powI (mem_enclose hx a ha) n

/-- **The upper end of the enclosure bounds every value.** -/
theorem le_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℚ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : I.hi ≤ c) : eval x f ≤ c :=
  (mem_enclose hx f h).2.trans hc

/-- The lower end of the enclosure bounds every value from below. -/
theorem ge_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℚ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : c ≤ I.lo) : c ≤ eval x f :=
  hc.trans (mem_enclose hx f h).1

end Formula

end Englib
