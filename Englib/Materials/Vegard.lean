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
# Alloys of compound semiconductors (Vegard's law)

An alloy `A₁₋ₓBₓ` (for example InGaAs) has a lattice constant between those of its ends:
`a(x) = (1 - x) aA + x aB`. Matching the substrate avoids defects.

## Main definitions

* `Vegard.lattice`.
* `Vegard.matching`: composition for a target lattice constant.

## Main statements

* `Vegard.lattice_mem`: the alloy lies between its two ends.
* `Vegard.lattice_matching`: **the composition found gives the target lattice constant**.

## Implementation notes

Vegard's law is an approximation; some alloys bow away from it.

## Tags

Vegard's law, lattice matching, compound semiconductors
-/

namespace Englib

namespace Vegard

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Lattice constant at the composition `x`. -/
def lattice (aA aB x : K) : K := (1 - x) * aA + x * aB

/-- Composition for a target `a`. -/
def matching (aA aB a : K) : K := (a - aA) / (aB - aA)

/-- The alloy lies between its two ends. -/
theorem lattice_mem {aA aB x : K} (h : aA ≤ aB) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    aA ≤ lattice aA aB x ∧ lattice aA aB x ≤ aB := by
  unfold lattice
  constructor <;> nlinarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The composition found gives the target lattice constant.** -/
theorem lattice_matching {aA aB : K} (h : aB ≠ aA) (a : K) : lattice aA aB
    (matching aA aB a) = a := by
  have : aB - aA ≠ 0 := sub_ne_zero.mpr h
  unfold lattice matching
  field_simp
  ring

end Vegard

end Englib
