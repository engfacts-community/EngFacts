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
# Implants that take load from the bone

A bone and a metal implant side by side share a load in proportion to their stiffness `E A`. Bone
that carries less load weakens over time.

## Main definitions

* `StressShielding.implantShare`: `Ei Ai / (Ei Ai + Eb Ab)`.

## Main statements

* `StressShielding.implantShare_mono`: **a stiffer implant takes more of the load**.
* `StressShielding.boneShare`: the bone takes the rest.

## Implementation notes

Bone and implant bonded and loaded along their length; a simple parallel-spring model.

## Tags

stress shielding, implant, biomaterials, bone
-/

namespace Englib

namespace StressShielding

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Share of the load taken by the implant: moduli `Ei`, `Eb` (Pa), areas `Ai`, `Ab` (m²). -/
def implantShare (Ei Ai Eb Ab : K) : K := Ei * Ai / (Ei * Ai + Eb * Ab)

/-- **A stiffer implant takes more of the load.** -/
theorem implantShare_mono {Ei Ei' Ai Eb Ab : K} (hi : 0 < Ei * Ai) (hb : 0 < Eb * Ab) (hA : 0 ≤ Ai)
    (h : Ei ≤ Ei') : implantShare Ei Ai Eb Ab ≤ implantShare Ei' Ai Eb Ab := by
  unfold implantShare
  have h' : Ei * Ai ≤ Ei' * Ai := mul_le_mul_of_nonneg_right h hA
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The bone takes the rest. -/
theorem boneShare {Ei Ai Eb Ab : K} (h : Ei * Ai + Eb * Ab ≠ 0) :
    1 - implantShare Ei Ai Eb Ab = Eb * Ab / (Ei * Ai + Eb * Ab) := by
  unfold implantShare
  field_simp
  ring

end StressShielding

end Englib
