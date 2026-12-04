/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cardiac output by indicator dilution

A dose `m` of indicator (dye, or cold saline) is injected; downstream its concentration `c i` is
sampled every `Δt`. The flow is the dose over the area under the curve (Stewart–Hamilton).

## Main definitions

* `Dilution.area`: `Δt ∑ cᵢ`.
* `Dilution.flow`: `m / area`.

## Main statements

* `Dilution.flow_mul_area`: **the flow times the area gives back the dose**.
* `Dilution.flow_anti`: a larger curve means a smaller flow.

## Implementation notes

The curve must be complete (recirculation removed); the area is a simple sum.

## Tags

cardiac output, indicator dilution, thermodilution, Stewart–Hamilton
-/

namespace Englib

namespace Dilution

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Area under the sampled curve. -/
def area {n : ℕ} (Δt : K) (c : Fin n → K) : K := Δt * ∑ i, c i

/-- Flow: dose `m` over the area. -/
def flow {n : ℕ} (m Δt : K) (c : Fin n → K) : K := m / area Δt c

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The flow times the area gives back the dose.** -/
theorem flow_mul_area {n : ℕ} (m : K) {Δt : K} {c : Fin n → K} (h : area Δt c ≠ 0) :
    flow m Δt c * area Δt c = m :=
  div_mul_cancel₀ m h

/-- A larger curve means a smaller flow. -/
theorem flow_anti {n : ℕ} {m Δt : K} {c c' : Fin n → K} (hm : 0 ≤ m) (hΔ : 0 ≤ Δt)
    (ha : 0 < area Δt c) (h : ∀ i, c i ≤ c' i) : flow m Δt c' ≤ flow m Δt c := by
  unfold flow
  apply div_le_div_of_nonneg_left hm ha
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) hΔ

end Dilution

end Englib
