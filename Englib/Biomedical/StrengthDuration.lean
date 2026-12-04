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
# Nerve stimulation pulses (Lapicque)

The current needed to excite a nerve with a pulse of duration `t` is `I = Irh (1 + c / t)`: the
rheobase `Irh` for very long pulses, and `c` the chronaxie.

## Main definitions

* `StrengthDuration.current`.
* `StrengthDuration.charge`: charge of the pulse `I t`.

## Main statements

* `StrengthDuration.current_chronaxie`: **at the chronaxie the current is twice the rheobase**.
* `StrengthDuration.current_anti`: longer pulses need less current.
* `StrengthDuration.charge_mono`: but more charge.

## Implementation notes

Empirical law; tissue and electrode properties are inside `Irh` and `c`.

## Tags

neural stimulation, strength-duration, chronaxie, rheobase
-/

namespace Englib

namespace StrengthDuration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Threshold current (A): rheobase `Irh` (A), chronaxie `c` (s), pulse duration `t` (s). -/
def current (Irh c t : K) : K := Irh * (1 + c / t)

/-- Charge of the threshold pulse (C). -/
def charge (Irh c t : K) : K := current Irh c t * t

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **At the chronaxie the current is twice the rheobase.** -/
theorem current_chronaxie {Irh c : K} (hc : c ≠ 0) : current Irh c c = 2 * Irh := by
  unfold current
  rw [div_self hc]
  ring

/-- Longer pulses need less current. -/
theorem current_anti {Irh c t t' : K} (hI : 0 ≤ Irh) (hc : 0 ≤ c) (ht : 0 < t) (h : t ≤ t') :
    current Irh c t' ≤ current Irh c t := by
  unfold current
  have := div_le_div_of_nonneg_left hc ht h
  nlinarith

/-- But more charge. -/
theorem charge_mono {Irh c t t' : K} (hI : 0 ≤ Irh) (ht : 0 < t) (h : t ≤ t') :
    charge Irh c t ≤ charge Irh c t' := by
  unfold charge current
  have e : ∀ s : K, s ≠ 0 → Irh * (1 + c / s) * s = Irh * (s + c) := fun s hs => by
    field_simp
  rw [e t ht.ne', e t' (by linarith)]
  nlinarith

end StrengthDuration

end Englib
