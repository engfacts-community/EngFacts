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
# Flexure levers for micro-manipulation

A piezo actuator moves a few micrometres with a large force. A flexure lever of ratio `n` gives `n`
times the motion and `1 / n` times the force.

## Main definitions

* `Flexure.outMotion`, `Flexure.outForce`, `Flexure.outStiffness`.

## Main statements

* `Flexure.work`: **the work out equals the work in**.
* `Flexure.spring`: a spring `k` at the input is seen as `k / n²` at the output.

## Implementation notes

Ideal lever: the stiffness and losses of the hinges are not modelled.

## Tags

micro-manipulation, flexure, lever, piezo
-/

namespace Englib

namespace Flexure

variable {K : Type} [Field K]

/-- Output motion. -/
def outMotion (n x : K) : K := n * x

/-- Output force. -/
def outForce (n F : K) : K := F / n

/-- Stiffness seen at the output. -/
def outStiffness (n k : K) : K := k / n ^ 2

/-- **The work out equals the work in.** -/
theorem work {n : K} (hn : n ≠ 0) (F x : K) : outForce n F * outMotion n x = F * x := by
  unfold outForce outMotion
  field_simp

/-- A spring `k` at the input is seen as `k / n²` at the output. -/
theorem spring {n : K} (hn : n ≠ 0) (k x : K) :
    outForce n (k * x) = outStiffness n k * outMotion n x := by
  unfold outForce outStiffness outMotion
  field_simp

end Flexure

end Englib
