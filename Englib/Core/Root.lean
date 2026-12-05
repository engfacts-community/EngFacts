/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Formula
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Roots of nonlinear equations

Many engineering answers are roots of an equation `f(t) = 0` with no closed form: the friction
factor of a pipe (Colebrook), the rate of return of a project, the temperature where heat in and
heat out balance. A solver finds a root `t*`. To check it, it is enough to give two numbers
`a ≤ t* ≤ b` close together where `f` has opposite signs: since `f` is continuous, a root lies
between them (the intermediate value theorem).

The formulas of `Englib.Core.Formula` are continuous wherever their range can be computed. So the
signs at `a` and `b` and one range on `[a, b]` prove that a root exists in `[a, b]`, for every
value of the other inputs in their ranges.

## Main statements

* `Formula.continuousOn_eval`: **a formula is continuous in one input over a range where its
  enclosure exists**.
* `Formula.exists_root`: **if `f ≤ 0` at `a` and `f ≥ 0` at `b` (or the other way round), `f` has a
  root in `[a, b]`**.

## Implementation notes

Only existence is proved, not that the root is the only one. The checker computes the signs and
the range with exact fractions.

## Tags

root, nonlinear equation, intermediate value theorem, bisection, continuity
-/

namespace Englib

namespace Formula

/-- A divisor range that passes `divI` does not contain 0. -/
lemma divI_ne_zero {I J K : Interval ℚ} (h : divI I J = some K) {y : ℝ}
    (hy : Interval.Mem y (toR J)) : y ≠ 0 := by
  unfold divI at h
  split_ifs at h with h1 h2
  · have : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast h1
    exact (this.trans_le hy.1).ne'
  · have : (J.hi : ℝ) < 0 := by exact_mod_cast h2
    exact (hy.2.trans_lt this).ne

/-- A range that passes `logI` is above 0. -/
lemma logI_pos {I K : Interval ℚ} (h : logI I = some K) {y : ℝ}
    (hy : Interval.Mem y (toR I)) : 0 < y := by
  unfold logI at h
  split_ifs at h with hc
  have : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hc.1
  exact this.trans_le hy.1

/-- **A formula is continuous in input `k` over `[a, b]` when its enclosure exists on a box that
holds the inputs for every `t` in `[a, b]`.** -/
theorem continuousOn_eval {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {s : Set ℝ}
    (hx : ∀ t ∈ s, InBox box (Function.update x0 k t)) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box f = some I →
      ContinuousOn (fun t => eval (Function.update x0 k t) f) s
  | var i, _, _ => by
    by_cases hi : i = k
    · subst hi
      have e : (fun t => eval (Function.update x0 i t) (var i)) = fun t => t := by
        funext t
        simp [eval]
      rw [e]
      exact continuousOn_id' s
    · simpa [eval, Function.update_of_ne hi] using continuousOn_const
  | const q, _, _ => continuousOn_const
  | add a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).add (continuousOn_eval hx b hb)
  | sub a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).sub (continuousOn_eval hx b hb)
  | mul a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).mul (continuousOn_eval hx b hb)
  | div a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).div (continuousOn_eval hx b hb)
      fun t ht => divI_ne_zero h (mem_enclose (hx t ht) b hb)
  | neg a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).neg
  | pow a n, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).pow n
  | sqrt a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).sqrt
  | exp a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).rexp
  | log a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (continuousOn_eval hx a ha).log
      fun t ht => (logI_pos h (mem_enclose (hx t ht) a ha)).ne'
  | pi, _, _ => continuousOn_const
  | sin a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact Real.continuous_sin.comp_continuousOn (continuousOn_eval hx a ha)
  | cos a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact Real.continuous_cos.comp_continuousOn (continuousOn_eval hx a ha)
  | table a pts, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (Table.continuous_interp pts (sorted_of_tableI h)).comp_continuousOn
      (continuousOn_eval hx a ha)
  | table2 a b rows, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (Table2.continuous_interp rows (sorted_of_table2I h)).comp_continuousOn
      ((continuousOn_eval hx a ha).prodMk (continuousOn_eval hx b hb))
  | atan a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact Real.continuous_arctan.comp_continuousOn (continuousOn_eval hx a ha)
  | asin a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact Real.continuous_arcsin.comp_continuousOn (continuousOn_eval hx a ha)

/-- **A root between two points of opposite sign**: if the formula is at most 0 at `a` and at
least 0 at `b` (or the other way round) and its enclosure exists on `[a, b]`, it is 0 at some `t`
in `[a, b]`. -/
theorem exists_root {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Set.Icc a b, InBox box (Function.update x0 k t)) {f : Formula}
    {I : Interval ℚ} (hI : enclose box f = some I)
    (hs : (eval (Function.update x0 k a) f ≤ 0 ∧ 0 ≤ eval (Function.update x0 k b) f) ∨
      (0 ≤ eval (Function.update x0 k a) f ∧ eval (Function.update x0 k b) f ≤ 0)) :
    ∃ t ∈ Set.Icc a b, eval (Function.update x0 k t) f = 0 := by
  have hc := continuousOn_eval hx f hI
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab hc ⟨h1, h2⟩
    exact ⟨t, ht, e⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hab hc ⟨h2, h1⟩
    exact ⟨t, ht, e⟩

end Formula

end Englib
