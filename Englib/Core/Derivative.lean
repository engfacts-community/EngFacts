/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Root
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Derivatives of formulas

`Formula.diff k f` is the derivative of the formula `f` with respect to input `k`, written as a
formula again (by the usual rules: sum, product, quotient, chain rule). Its range on a box,
computed by `Formula.enclose`, bounds the slope of `f` there.

This gives two checks. If the slope stays above 0 (or below 0) over a range, the formula only
grows (or only falls) there, so an equation `f = 0` has at most one root in that range. And the
slope bounds how much the result changes when one input changes (a sensitivity).

## Main definitions

* `Formula.diff k f`: the derivative of `f` with respect to input `k`.

## Main statements

* `Formula.hasDerivAt_eval`: **where the range of `diff k f` exists, `diff k f` is the derivative
  of `f` with respect to input `k`**.
* `Formula.strictMonoOn_of_diff`, `Formula.strictAntiOn_of_diff`: **a slope range above 0 (below
  0) on `[a, b]` means the formula strictly grows (falls) on `[a, b]`**.

## Implementation notes

A table has no derivative at its points, so its derivative is written `1 / 0`, which has no
range: a check that needs the slope of a table is refused.

The range of the derivative exists only where every step is defined: no divisor range contains 0,
and the argument of a square root or a logarithm is not 0. That is exactly where the rules hold.

## Tags

derivative, symbolic differentiation, chain rule, monotone, sensitivity
-/

namespace Englib

namespace Formula

/-- The derivative of a formula with respect to input `k`. -/
def diff (k : ℕ) : Formula → Formula
  | var i => const (if i = k then 1 else 0)
  | const _ => const 0
  | add a b => add (diff k a) (diff k b)
  | sub a b => sub (diff k a) (diff k b)
  | mul a b => add (mul (diff k a) b) (mul a (diff k b))
  | div a b => div (sub (mul (diff k a) b) (mul a (diff k b))) (pow b 2)
  | neg a => neg (diff k a)
  | pow _ 0 => const 0
  | pow a (n + 1) => mul (mul (const (n + 1)) (pow a n)) (diff k a)
  | sqrt a => div (diff k a) (mul (const 2) (sqrt a))
  | exp a => mul (exp a) (diff k a)
  | log a => div (diff k a) a
  | pi => const 0
  | sin a => mul (cos a) (diff k a)
  | cos a => mul (neg (sin a)) (diff k a)
  | table _ _ => div (const 1) (const 0)
  | table2 _ _ _ => div (const 1) (const 0)
  | atan a => mul (div (const 1) (add (const 1) (pow a 2))) (diff k a)
  | asin a => mul (div (const 1) (sqrt (sub (const 1) (pow a 2)))) (diff k a)

/-- The parts of a product have ranges when the product has one. -/
lemma mul_parts {box : Array (Interval ℚ)} {p q : Formula} {J : Interval ℚ}
    (h : enclose box (mul p q) = some J) :
    ∃ P Q, enclose box p = some P ∧ enclose box q = some Q := by
  simp only [enclose] at h
  cases hp : enclose box p <;> cases hq : enclose box q <;> rw [hp, hq] at h <;>
    simp only [reduceCtorEq] at h
  exact ⟨_, _, rfl, rfl⟩

/-- The parts of a quotient have ranges when the quotient has one, and the divisor range passes
`divI`. -/
lemma div_parts {box : Array (Interval ℚ)} {p q : Formula} {J : Interval ℚ}
    (h : enclose box (div p q) = some J) :
    ∃ P Q, enclose box p = some P ∧ enclose box q = some Q ∧ divI P Q = some J := by
  simp only [enclose] at h
  cases hp : enclose box p <;> cases hq : enclose box q <;> rw [hp, hq] at h <;>
    simp only [reduceCtorEq] at h
  exact ⟨_, _, rfl, rfl, h⟩

/-- **Where the range of `diff k f` exists, `diff k f` is the derivative of `f` with respect to
input `k`** (the other inputs fixed at `x0`). -/
theorem hasDerivAt_eval {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {t : ℝ}
    (hx : InBox box (Function.update x0 k t)) :
    ∀ (f : Formula) {J : Interval ℚ}, enclose box (diff k f) = some J →
      HasDerivAt (fun s => eval (Function.update x0 k s) f)
        (eval (Function.update x0 k t) (diff k f)) t
  | var i, _, _ => by
    by_cases hi : i = k
    · subst hi
      have e : (fun s => eval (Function.update x0 i s) (var i)) = fun s => s := by
        funext s
        simp [eval]
      rw [e]
      simpa [diff, eval] using hasDerivAt_id' t
    · have e : (fun s => eval (Function.update x0 k s) (var i)) = fun _ => x0 i := by
        funext s
        simp [eval, Function.update_of_ne hi]
      rw [e]
      simpa [diff, eval, hi] using hasDerivAt_const t (x0 i)
  | const q, _, _ => by simpa [diff, eval] using hasDerivAt_const t (q : ℝ)
  | pi, _, _ => by simpa [diff, eval] using hasDerivAt_const t Real.pi
  | add a b, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hb : enclose box (diff k b) <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (hasDerivAt_eval hx a ha).add (hasDerivAt_eval hx b hb)
  | sub a b, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hb : enclose box (diff k b) <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact (hasDerivAt_eval hx a ha).sub (hasDerivAt_eval hx b hb)
  | mul a b, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hb : enclose box (diff k b) <;>
      cases hA : enclose box a <;> cases hB : enclose box b <;> rw [ha, hb, hA, hB] at h <;>
      simp only [reduceCtorEq] at h
    convert (hasDerivAt_eval hx a ha).mul (hasDerivAt_eval hx b hb) using 1
    all_goals rfl
  | div a b, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hb : enclose box (diff k b) <;>
      cases hA : enclose box a <;> cases hB : enclose box b <;> rw [ha, hb, hA, hB] at h <;>
      simp only [reduceCtorEq] at h
    have hne : eval (Function.update x0 k t) b ^ 2 ≠ 0 :=
      divI_ne_zero h (mem_powI (mem_enclose hx b hB) 2)
    convert (hasDerivAt_eval hx a ha).div (hasDerivAt_eval hx b hb)
      (pow_ne_zero_iff two_ne_zero |>.1 hne) using 1
    all_goals rfl
  | neg a, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact (hasDerivAt_eval hx a ha).neg
  | pow a 0, _, _ => by simpa [diff, eval] using hasDerivAt_const t (1 : ℝ)
  | pow a (n + 1), J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    convert (hasDerivAt_eval hx a ha).pow (n + 1) using 1
    all_goals first | rfl | simp [diff, eval]
  | sqrt a, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hS : sqrtI ‹Interval ℚ› <;> rw [hS] at h <;> simp only [reduceCtorEq] at h
    have hne : 2 * Real.sqrt (eval (Function.update x0 k t) a) ≠ 0 := by
      refine divI_ne_zero h ?_
      rw [toR_mul, toR_const]
      refine Interval.mem_mul ?_ (mem_sqrtI (mem_enclose hx a hA) hS)
      simpa using Interval.mem_const (2 : ℝ)
    have h0 : eval (Function.update x0 k t) a ≠ 0 := by
      intro e
      simp [e] at hne
    convert (hasDerivAt_eval hx a ha).sqrt h0 using 1
    all_goals rfl
  | exp a, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    convert (hasDerivAt_eval hx a ha).exp using 1
    all_goals rfl
  | log a, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    have h0 : eval (Function.update x0 k t) a ≠ 0 :=
      divI_ne_zero h (mem_enclose hx a hA)
    convert (hasDerivAt_eval hx a ha).log h0 using 1
    all_goals rfl
  | sin a, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    convert (hasDerivAt_eval hx a ha).sin using 1
    all_goals rfl
  | cos a, J, h => by
    simp only [diff, enclose] at h
    cases ha : enclose box (diff k a) <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    convert (hasDerivAt_eval hx a ha).cos using 1
    all_goals rfl
  | table a pts, J, h => by
    simp [diff, enclose, divI, Interval.const] at h
  | table2 a b rows, J, h => by
    simp [diff, enclose, divI, Interval.const] at h
  | atan a, J, h => by
    obtain ⟨_, Q, -, hQ⟩ := mul_parts h
    convert (hasDerivAt_eval hx a hQ).arctan using 1
    all_goals rfl
  | asin a, J, h => by
    obtain ⟨P, Q, hP, hQ⟩ := mul_parts h
    obtain ⟨_, D, -, hD, hdiv⟩ := div_parts hP
    have hne : Real.sqrt (1 - eval (Function.update x0 k t) a ^ 2) ≠ 0 := by
      have := divI_ne_zero hdiv (mem_enclose hx _ hD)
      simpa [eval] using this
    have hpos : 0 < 1 - eval (Function.update x0 k t) a ^ 2 := by
      by_contra hc
      exact hne (Real.sqrt_eq_zero'.2 (not_lt.1 hc))
    have h1 : eval (Function.update x0 k t) a ≠ -1 := by
      intro e; rw [e] at hpos; norm_num at hpos
    have h2 : eval (Function.update x0 k t) a ≠ 1 := by
      intro e; rw [e] at hpos; norm_num at hpos
    convert (Real.hasDerivAt_arcsin h1 h2).comp t (hasDerivAt_eval hx a hQ) using 1
    all_goals rfl

/-- **A slope range above 0 on `[a, b]` means the formula strictly grows on `[a, b]`** (in input
`k`, the other inputs fixed). -/
theorem strictMonoOn_of_diff {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, InBox box (Function.update x0 k t)) {f : Formula}
    {I J : Interval ℚ} (hI : enclose box f = some I) (hJ : enclose box (diff k f) = some J)
    (hpos : 0 < J.lo) : StrictMonoOn (fun t => eval (Function.update x0 k t) f) (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_eval hx f hI) fun t ht => ?_
  have ht' := hx t (interior_subset ht)
  rw [(hasDerivAt_eval ht' f hJ).deriv]
  have hm := (mem_enclose ht' _ hJ).1
  change ((J.lo : ℚ) : ℝ) ≤ _ at hm
  exact lt_of_lt_of_le (by exact_mod_cast hpos) hm

/-- **A slope range below 0 on `[a, b]` means the formula strictly falls on `[a, b]`.** -/
theorem strictAntiOn_of_diff {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, InBox box (Function.update x0 k t)) {f : Formula}
    {I J : Interval ℚ} (hI : enclose box f = some I) (hJ : enclose box (diff k f) = some J)
    (hneg : J.hi < 0) : StrictAntiOn (fun t => eval (Function.update x0 k t) f) (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (continuousOn_eval hx f hI) fun t ht => ?_
  have ht' := hx t (interior_subset ht)
  rw [(hasDerivAt_eval ht' f hJ).deriv]
  have hm := (mem_enclose ht' _ hJ).2
  change _ ≤ ((J.hi : ℚ) : ℝ) at hm
  exact lt_of_le_of_lt hm (by exact_mod_cast hneg)

end Formula

end Englib
