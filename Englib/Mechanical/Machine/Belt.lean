/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Calculus
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Belts and ropes around a drum

## Main definitions

* `Belt.IsSliding`: pull along a belt about to slide.

## Main statements

* `Belt.IsSliding.eq`: **the pull grows exponentially with the angle**.
* `Belt.power_le`: most power a belt carries.

## Implementation notes

Thin, flexible belt at low speed; the same friction everywhere.

## Tags

belt, capstan, friction
-/

namespace Englib

namespace Belt

/-- Pull `T` at the angle `θ` around a drum, with friction `f`, about to slide. -/
structure IsSliding (f : ℝ) (T : ℝ → ℝ) : Prop where
  /-- Balance of a small piece. -/
  balance : ∀ θ, HasDerivAt T (f * T θ) θ

/-- **The pull grows exponentially with the angle.** -/
theorem IsSliding.eq {f : ℝ} {T : ℝ → ℝ} (h : IsSliding f T) (θ : ℝ) :
    T θ = T 0 * Real.exp (f * θ) := by
  have hd (θ : ℝ) : HasDerivAt (fun θ => T θ * Real.exp (-(f * θ))) 0 θ := by
    have e := (h.balance θ).fun_mul (((hasDerivAt_id' θ).const_mul f).fun_neg.exp)
    convert e using 1
    ring
  have k := eq_of_hasDerivAt (g := fun _ => T 0) hd (fun θ => hasDerivAt_const θ (T 0))
    (by simp) θ
  have k' : T θ * Real.exp (-(f * θ)) = T 0 := k
  rw [← k', mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Most power** at the speed `v`: the tight side pulls at most `P`, the slack one at least
`P / e` when the belt holds (`e = exp (f θ)`). -/
theorem power_le {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t s P e v : K}
    (he : 1 ≤ e) (hv : 0 ≤ v) (ht : t ≤ P) (hs : t ≤ e * s) :
    (t - s) * v ≤ P * (1 - 1 / e) * v := by
  refine mul_le_mul_of_nonneg_right ?_ hv
  have he0 : 0 < e := zero_lt_one.trans_le he
  have h1 : t / e ≤ s := by rwa [div_le_iff₀' he0]
  have h2 : 0 ≤ 1 - 1 / e := sub_nonneg.mpr ((div_le_one he0).mpr he)
  have h3 := mul_le_mul_of_nonneg_right ht h2
  have h4 : t * (1 - 1 / e) = t - t / e := by ring
  linarith

end Belt

end Englib
