/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic layer deposition

Atomic layer deposition grows a film by a fixed thickness `g` per cycle (from the process).

## Main definitions

* `AtomicLayer.cycles`: `⌈t / g⌉`.

## Main statements

* `AtomicLayer.reaches`: **the film is at least `t` thick**.
* `AtomicLayer.cycles_least`: no fewer cycles reach it.

## Implementation notes

Steady growth per cycle (after the first cycles on a new surface).

## Tags

nanofabrication, atomic layer deposition, thin films
-/

namespace Englib

namespace AtomicLayer



/-- Cycles to grow at least `t` at `g` per cycle. -/
def cycles (t g : ℚ) : ℕ := ⌈t / g⌉₊

/-- **The film is at least `t` thick.** -/
theorem reaches {t g : ℚ} (hg : 0 < g) : t ≤ cycles t g * g := by
  unfold cycles
  have := Nat.le_ceil (t / g)
  rwa [div_le_iff₀ hg] at this

/-- No fewer cycles reach it. -/
theorem cycles_least {t g : ℚ} (hg : 0 < g) {n : ℕ} (h : t ≤ n * g) : cycles t g ≤ n := by
  unfold cycles
  rw [Nat.ceil_le, div_le_iff₀ hg]
  exact h

end AtomicLayer

end Englib
