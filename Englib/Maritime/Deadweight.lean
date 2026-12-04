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
# Deadweight

At a given draught a ship displaces `Δ` (t). The empty ship weighs `L` (lightship); the rest,
`Δ − L`, is the deadweight. Fuel, water, stores and crew `c` come out of it; what is left is cargo.

## Main definitions

* `Deadweight.deadweight`: `Δ − L`.
* `Deadweight.cargo`: `Δ − L − c`.

## Main statements

* `Deadweight.fits_iff`: **cargo `x` fits exactly when `L + c + x ≤ Δ`**.
* `Deadweight.cargo_anti`: more consumables, less cargo.

## Implementation notes

The displacement at the load line comes from the hydrostatic tables; strength and stability are
separate checks.

## Tags

naval architecture, deadweight, cargo
-/

namespace Englib

namespace Deadweight

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Deadweight `Δ − L` (t). -/
def deadweight (Δ L : K) : K := Δ - L

/-- Cargo capacity `Δ − L − c` (t). -/
def cargo (Δ L c : K) : K := deadweight Δ L - c

/-- **A cargo `x` fits exactly when `L + c + x ≤ Δ`.** -/
theorem fits_iff {Δ L c x : K} : x ≤ cargo Δ L c ↔ L + c + x ≤ Δ := by
  unfold cargo deadweight
  constructor <;> intro h <;> linarith

/-- More consumables, less cargo. -/
theorem cargo_anti {Δ L c c' : K} (h : c ≤ c') : cargo Δ L c' ≤ cargo Δ L c := by
  unfold cargo
  linarith

end Deadweight

end Englib
