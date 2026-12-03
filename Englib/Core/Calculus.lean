/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with the same derivative

## Main definitions

None.

## Main statements

* `eq_of_hasDerivAt`: same derivative and same start, so equal.

## Implementation notes

Used by models given by differential equations.

## Tags

derivative, uniqueness
-/

namespace Englib

/-- Two functions with the same derivative and the same start are equal. -/
theorem eq_of_hasDerivAt {f g f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (f' x) x) (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have h : f x - g x = f 0 - g 0 := is_const_of_deriv_eq_zero (f := fun x => f x - g x)
    (fun x => ((hf x).fun_sub (hg x)).differentiableAt)
    (fun x => by rw [((hf x).fun_sub (hg x)).deriv, sub_self]) x 0
  rw [h0, sub_self] at h
  exact sub_eq_zero.mp h

end Englib
