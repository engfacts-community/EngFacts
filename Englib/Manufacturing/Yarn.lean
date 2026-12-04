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
# Yarn counts

A yarn of mass `m` (g) and length `L` (m) has the linear density `tex` (g per 1000 m), `denier`
(g per 9000 m) and the metric count `Nm` (m per g). These are the definitions of the units.

## Main definitions

* `Yarn.tex`, `Yarn.denier`, `Yarn.metricCount`.

## Main statements

* `Yarn.denier_eq`: **denier is 9 times tex**.
* `Yarn.tex_mul_count`: tex times metric count is 1000.
* `Yarn.tex_ply`: `k` yarns twisted together have `k` times the tex.

## Implementation notes

Plying ignores the shortening by the twist.

## Tags

textile technology, yarn count, tex, denier
-/

namespace Englib

namespace Yarn

variable {K : Type} [Field K]

/-- Linear density (tex). -/
def tex (m L : K) : K := 1000 * m / L

/-- Linear density (denier). -/
def denier (m L : K) : K := 9000 * m / L

/-- Metric count (m/g). -/
def metricCount (m L : K) : K := L / m

/-- **Denier is 9 times tex.** -/
theorem denier_eq (m L : K) : denier m L = 9 * tex m L := by
  unfold denier tex
  ring

/-- Tex times metric count is 1000. -/
theorem tex_mul_count {m L : K} (hm : m ≠ 0) (hL : L ≠ 0) : tex m L * metricCount m L = 1000 := by
  unfold tex metricCount
  field_simp

/-- `k` yarns twisted together have `k` times the tex. -/
theorem tex_ply (k m L : K) : tex (k * m) L = k * tex m L := by
  unfold tex
  ring

end Yarn

end Englib
