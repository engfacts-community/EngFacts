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
# Electric lines: voltage, losses and transformers

## Main definitions

* `PowerLine.IsFlow`: voltages and current of a line, as complex numbers written in two parts.
* `PowerLine.Transformer`: ideal transformer.

## Main statements

* `PowerLine.IsFlow.active`, `reactive`: what is sent is what is received plus what the line takes.
* `PowerLine.IsFlow.voltage_sq`: **exact voltage at the far end**.
* `PowerLine.IsFlow.loss_eq`: losses from the power received.
* `PowerLine.loss_anti`: **a higher voltage, less loss**.
* `PowerLine.Transformer.power`: an ideal transformer keeps the power.
* `PowerLine.Transformer.seen`: the load seen through it.

## Implementation notes

Short line (no capacitance), one phase, steady state. The voltage of the far end is taken as the
real direction.

## Tags

power line, voltage drop, losses, power factor, transformer
-/

namespace Englib

namespace PowerLine

variable {K : Type} [Field K]

/-- A line with resistance `R` and reactance `X`. The far voltage is `V` (real), the current
`(a, b)`, and the voltage sent `(e, f)`. -/
structure IsFlow (R X V a b e f : K) : Prop where
  /-- Ohm's law, real part. -/
  re : e = V + R * a - X * b
  /-- Ohm's law, imaginary part. -/
  im : f = R * b + X * a

namespace IsFlow

variable {R X V a b e f : K}

/-- **Active power**: sent is received plus the losses `R |I|²`. -/
theorem active (h : IsFlow R X V a b e f) :
    e * a + f * b = V * a + R * (a ^ 2 + b ^ 2) := by
  rw [h.re, h.im]
  ring

/-- **Reactive power**: sent is received plus what the line takes, `X |I|²`. -/
theorem reactive (h : IsFlow R X V a b e f) :
    f * a - e * b = -(V * b) + X * (a ^ 2 + b ^ 2) := by
  rw [h.re, h.im]
  ring

/-- **Exact voltage**, with the power received `P = V a` and `Q = -V b`. -/
theorem voltage_sq (h : IsFlow R X V a b e f) {P Q : K} (hP : P = V * a) (hQ : Q = -(V * b)) :
    e ^ 2 + f ^ 2 =
      V ^ 2 + 2 * (R * P + X * Q) + (R ^ 2 + X ^ 2) * (a ^ 2 + b ^ 2) := by
  rw [h.re, h.im, hP, hQ]
  ring

/-- Losses from the power received. -/
theorem loss_eq (hV : V ≠ 0) {P Q : K} (hP : P = V * a) (hQ : Q = -(V * b)) :
    R * (a ^ 2 + b ^ 2) = R * (P ^ 2 + Q ^ 2) / V ^ 2 := by
  rw [hP, hQ]
  field_simp

end IsFlow

/-- **A higher voltage, less loss**, for the same power. -/
theorem loss_anti [LinearOrder K] [IsStrictOrderedRing K] {R P Q V W : K} (hR : 0 ≤ R)
    (hV : 0 < V) (h : V ≤ W) :
    R * (P ^ 2 + Q ^ 2) / W ^ 2 ≤ R * (P ^ 2 + Q ^ 2) / V ^ 2 :=
  div_le_div_of_nonneg_left (mul_nonneg hR (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (pow_pos hV 2) (pow_le_pow_left₀ hV.le h 2)

/-- **Reactive power costs losses**: without it, the losses are the least. -/
theorem loss_min [LinearOrder K] [IsStrictOrderedRing K] {R P Q V : K} (hR : 0 ≤ R) :
    R * P ^ 2 / V ^ 2 ≤ R * (P ^ 2 + Q ^ 2) / V ^ 2 := by
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg V)
  have := mul_nonneg hR (sq_nonneg Q)
  linarith

/-- An ideal transformer with the turns ratio `n`. -/
structure Transformer (K : Type) [Field K] where
  /-- Turns ratio. -/
  n : K
  /-- Voltage on the first side. -/
  v₁ : K
  /-- Current on the first side. -/
  i₁ : K
  /-- Voltage on the second side. -/
  v₂ : K
  /-- Current on the second side. -/
  i₂ : K
  /-- Voltages follow the turns. -/
  voltage : v₁ = n * v₂
  /-- Currents follow the turns the other way. -/
  current : i₂ = n * i₁

namespace Transformer

variable (t : Transformer K)

/-- **An ideal transformer keeps the power.** -/
theorem power : t.v₁ * t.i₁ = t.v₂ * t.i₂ := by
  rw [t.voltage, t.current]
  ring

/-- A load `z` on the second side looks like `n² z` from the first side. -/
theorem seen {z : K} (hz : t.v₂ = z * t.i₂) : t.v₁ = t.n ^ 2 * z * t.i₁ := by
  rw [t.voltage, hz, t.current]
  ring

end Transformer

end PowerLine

end Englib
