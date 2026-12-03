/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piston engines and gas turbines

## Main definitions

* `Engine.IsOtto`: ideal petrol engine, from its four temperatures.
* `Engine.IsBrayton`: ideal gas turbine.

## Main statements

* `Engine.IsOtto.efficiency`: it only depends on the compression; `le_carnot`.
* `Engine.ratio_lt`: **more compression, more efficiency**.
* `Engine.IsBrayton.efficiency`, `Engine.best_work`: **compression that gives the most work**.

## Implementation notes

Ideal gas, no friction, no heat lost; real engines reach less.

## Tags

engine, Otto, Brayton, efficiency
-/

namespace Englib

namespace Engine

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Temperatures: start 1, compressed 2, burnt 3, expanded 4. Compression and expansion change the
temperature by the same factor `c`. -/
structure IsOtto (c T₁ T₂ T₃ T₄ : K) : Prop where
  /-- Compression heats the gas. -/
  factor : 1 < c
  /-- Temperatures are absolute. -/
  cold : 0 < T₁
  /-- Burning heats the gas. -/
  burn : T₂ < T₃
  /-- Compression. -/
  compress : T₂ = T₁ * c
  /-- Expansion. -/
  expand : T₃ = T₄ * c

namespace IsOtto

variable {c T₁ T₂ T₃ T₄ : K}

/-- **Efficiency**: work (heat in minus heat out) over heat in. -/
theorem efficiency (h : IsOtto c T₁ T₂ T₃ T₄) :
    ((T₃ - T₂) - (T₄ - T₁)) / (T₃ - T₂) = 1 - 1 / c := by
  have hc : c ≠ 0 := (zero_lt_one.trans h.factor).ne'
  have hd : T₃ - T₂ ≠ 0 := (sub_pos.mpr h.burn).ne'
  rw [sub_div, div_self hd, sub_right_inj, div_eq_div_iff hd hc, h.compress, h.expand]
  ring

/-- It stays below the limit of Carnot for its hottest and coldest temperatures. -/
theorem le_carnot (h : IsOtto c T₁ T₂ T₃ T₄) : 1 - 1 / c < 1 - T₁ / T₃ := by
  have hc : 0 < c := zero_lt_one.trans h.factor
  have h3 : 0 < T₃ := ((h.compress ▸ mul_pos h.cold hc : 0 < T₂)).trans h.burn
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ h3 hc, ← h.compress, one_mul]
  exact h.burn

end IsOtto

/-- **More compression, more efficiency**: volume ratio `r`, heat ratio `g`, factor `r^(g-1)`. -/
theorem ratio_lt {g r s : ℝ} (hg : 1 < g) (hr : 1 ≤ r) (hs : r < s) :
    1 - 1 / r ^ (g - 1) < 1 - 1 / s ^ (g - 1) := by
  have h0 : 0 < r := by linarith
  have := Real.rpow_lt_rpow h0.le hs (sub_pos.mpr hg)
  have hp := Real.rpow_pos_of_pos h0 (g - 1)
  linarith [one_div_lt_one_div_of_lt hp this]

/-- Gas turbine: heat is added and removed at constant pressure; the temperatures follow the same
equations. -/
abbrev IsBrayton (c T₁ T₂ T₃ T₄ : K) : Prop := IsOtto c T₁ T₂ T₃ T₄

/-- Efficiency of the ideal gas turbine. -/
theorem IsBrayton.efficiency {c T₁ T₂ T₃ T₄ : K} (h : IsBrayton c T₁ T₂ T₃ T₄) :
    ((T₃ - T₂) - (T₄ - T₁)) / (T₃ - T₂) = 1 - 1 / c := IsOtto.efficiency h

/-- **Most work** between the temperatures `T₁` and `T₃`: the best factor has `c² = T₃ / T₁`. -/
theorem best_work {T₁ T₃ c b : K} (h1 : 0 < T₁) (hc : 0 < c)
    (he : T₁ * b ^ 2 = T₃) :
    T₃ - T₁ * c - (T₃ / c - T₁) ≤ T₃ - T₁ * b - (T₃ / b - T₁) := by
  have e : T₃ - T₁ * b - (T₃ / b - T₁) - (T₃ - T₁ * c - (T₃ / c - T₁)) =
      T₁ * (c - b) ^ 2 / c := by
    rw [← he]
    field_simp
    ring
  have : 0 ≤ T₁ * (c - b) ^ 2 / c := by positivity
  linarith

end Engine

end Englib
