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
# Conductance of molecular junctions (Landauer)

A molecule between two electrodes conducts through a few channels. Channel `i` lets electrons
through with the probability `T i` (from 0 to 1), and the conductance is `G₀ ∑ T i`.
`G₀ = 2e²/h` is the conductance quantum; it is an input here.

## Main definitions

* `Landauer.conductance`: `G₀ ∑ Tᵢ`.

## Main statements

* `Landauer.conductance_le`: **`N` channels conduct at most `N G₀`**.
* `Landauer.conductance_nonneg`: the conductance is never negative.
* `Landauer.conductance_mono`: more transparent channels conduct more.

## Implementation notes

Coherent transport at low voltage and low temperature.

## Tags

molecular electronics, Landauer, conductance quantum, transmission
-/

namespace Englib

namespace Landauer

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset

/-- Conductance of `N` channels with transmissions `T i`. -/
def conductance {N : ℕ} (G₀ : K) (T : Fin N → K) : K := G₀ * ∑ i, T i

/-- **`N` channels conduct at most `N G₀`.** -/
theorem conductance_le {N : ℕ} {G₀ : K} {T : Fin N → K} (hG : 0 ≤ G₀) (h1 : ∀ i, T i ≤ 1) :
    conductance G₀ T ≤ N * G₀ := by
  unfold conductance
  have : ∑ i, T i ≤ N := by
    calc ∑ i, T i ≤ ∑ _i : Fin N, (1 : K) := sum_le_sum fun i _ => h1 i
      _ = N := by simp
  nlinarith

/-- The conductance is never negative. -/
theorem conductance_nonneg {N : ℕ} {G₀ : K} {T : Fin N → K} (hG : 0 ≤ G₀) (h0 : ∀ i, 0 ≤ T i) :
    0 ≤ conductance G₀ T :=
  mul_nonneg hG (sum_nonneg fun i _ => h0 i)

/-- More transparent channels conduct more. -/
theorem conductance_mono {N : ℕ} {G₀ : K} {T T' : Fin N → K} (hG : 0 ≤ G₀) (h : ∀ i, T i ≤ T' i) :
    conductance G₀ T ≤ conductance G₀ T' :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) hG

end Landauer

end Englib
