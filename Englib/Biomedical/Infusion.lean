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
# Setting an infusion pump

A drug is prescribed as a dose rate `D` (mg per kg of body weight per hour). The bag holds `C`
mg/mL.

## Main definitions

* `Infusion.rate`: pump rate (mL/h).
* `Infusion.dose`: dose received (mg/kg) after `t` hours at a rate `r`.
* `Infusion.drops`: drops per minute for a giving set of `n` drops per mL.

## Main statements

* `Infusion.dose_rate`: **the rate found gives exactly the prescribed dose**.
* `Infusion.empty`: when a bag of volume `V` is empty.

## Implementation notes

Arithmetic only. Prescribing is not engineering: the numbers come from the prescriber.

## Tags

infusion pump, dose rate, medical devices
-/

namespace Englib

namespace Infusion

variable {K : Type} [Field K]

/-- Pump rate (mL/h): dose rate `D` (mg/kg/h), weight `W` (kg), concentration `C` (mg/mL). -/
def rate (D W C : K) : K := D * W / C

/-- Dose (mg/kg) after `t` hours at a rate `r`. -/
def dose (r C W t : K) : K := r * C * t / W

/-- Drops per minute for `n` drops per mL. -/
def drops (r n : K) : K := r * n / 60

/-- **The rate found gives exactly the prescribed dose.** -/
theorem dose_rate {D W C : K} (hW : W ≠ 0) (hC : C ≠ 0) (t : K) :
    dose (rate D W C) C W t = D * t := by
  unfold dose rate
  field_simp

/-- A bag of volume `V` is empty after `V / r` hours. -/
theorem empty {r V : K} (hr : r ≠ 0) : r * (V / r) = V := by
  field_simp

end Infusion

end Englib
