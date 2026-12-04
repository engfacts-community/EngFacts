/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drug loading of nanocarriers

Of a drug mass `a` added, `d` ends up in carriers of mass `c`. The encapsulation efficiency is
`d / a`; the loading content is `d / (d + c)`.

## Main definitions

* `Nanocarrier.efficiency`, `Nanocarrier.content`.

## Main statements

* `Nanocarrier.content_lt_one`: **the content is below 1**.
* `Nanocarrier.content_mono`: more drug loaded, higher content.

## Tags

nanobiotechnology, drug delivery, encapsulation efficiency, loading
-/

namespace Englib

namespace Nanocarrier

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Encapsulation efficiency. -/
def efficiency (d a : K) : K := d / a

/-- Loading content. -/
def content (d c : K) : K := d / (d + c)

/-- **The content is below 1.** -/
theorem content_lt_one {d c : K} (hd : 0 ≤ d) (hc : 0 < c) : content d c < 1 := by
  unfold content
  rw [div_lt_one (by linarith)]
  linarith

/-- More drug loaded, higher content. -/
theorem content_mono {d d' c : K} (hd : 0 ≤ d) (hc : 0 < c) (h : d ≤ d') :
    content d c ≤ content d' c := by
  unfold content
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Nanocarrier

end Englib
