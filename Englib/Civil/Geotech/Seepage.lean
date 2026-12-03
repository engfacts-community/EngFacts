/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Water in soil

## Main definitions

* `Geotech.darcy`: flow through soil (Darcy's law).
* `Geotech.acrossLayers`: permeability of layers crossed one after the other.
* `Geotech.alongLayers`: permeability of layers side by side.
* `Geotech.Column`: effective stress (carried by the grains) under a ground water table.

## Main statements

* `Geotech.darcy_acrossLayers`: the same flow crosses every layer.
* `Geotech.across_le_along`: **water passes along layers at least as easily as across them**.
* `Geotech.Column.effective_eq`: total stress minus water pressure.
* `Geotech.boiling_iff`: **upward flow lifts the grains beyond the critical gradient**.
* `Geotech.Column.effective_anti`: a rising water table takes stress away from the grains.

## Implementation notes

Steady slow flow in saturated soil, one direction. Permeability is evidence and varies by powers of
ten between soils. Suction above the water table is not covered.

## Tags

soil, seepage, Darcy, permeability, effective stress, critical gradient
-/

open Finset

namespace Englib

namespace Geotech

variable {K : Type} [Field K]

/-- Flow per unit area: permeability times head loss over length. -/
def darcy (k dh L : K) : K := k * (dh / L)

section Layers

variable {ι : Type} [Fintype ι]

/-- Permeability across layers of thickness `d i`. -/
def acrossLayers (k d : ι → K) : K := (∑ i, d i) / ∑ i, d i / k i

/-- Permeability along the layers. -/
def alongLayers (k d : ι → K) : K := (∑ i, k i * d i) / ∑ i, d i

/-- **The same flow `q` crosses every layer**: the head losses add up to the one given by
`acrossLayers`. -/
theorem darcy_acrossLayers {k d : ι → K} {q : K} (hd : ∑ i, d i ≠ 0)
    (hk : ∑ i, d i / k i ≠ 0) :
    darcy (acrossLayers k d) (∑ i, q * (d i / k i)) (∑ i, d i) = q := by
  unfold darcy acrossLayers
  rw [← mul_sum]
  field_simp

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Water passes along layers at least as easily as across them.** -/
theorem across_le_along [Nonempty ι] {k d : ι → K} (hk : ∀ i, 0 < k i) (hd : ∀ i, 0 < d i) :
    acrossLayers k d ≤ alongLayers k d := by
  have h1 : 0 < ∑ i, d i := sum_pos (fun i _ => hd i) univ_nonempty
  have h2 : 0 < ∑ i, d i / k i := sum_pos (fun i _ => div_pos (hd i) (hk i)) univ_nonempty
  unfold acrossLayers alongLayers
  rw [div_le_div_iff₀ h2 h1, ← sq]
  have key := sum_mul_sq_le_sq_mul_sq' hk hd
  exact key
where
  /-- Cauchy-Schwarz for these sums. -/
  sum_mul_sq_le_sq_mul_sq' {k d : ι → K} (hk : ∀ i, 0 < k i) (hd : ∀ i, 0 < d i) :
      (∑ i, d i) ^ 2 ≤ (∑ i, k i * d i) * ∑ i, d i / k i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => (mul_pos (hk i) (hd i)).le)
      (fun i _ => (div_pos (hd i) (hk i)).le) fun i _ => le_of_eq ?_
    have := (hk i).ne'
    field_simp

end Layers

/-- Soil at some depth, with the water table above it. -/
structure Column (K : Type) where
  /-- Weight of the moist soil above the water table, per unit volume. -/
  moist : K
  /-- Weight of the saturated soil. -/
  saturated : K
  /-- Weight of water. -/
  water : K
  /-- Depth of the point. -/
  depth : K
  /-- Depth of the water table, at most `depth`. -/
  table : K

namespace Column

variable (c : Column K)

/-- Total stress. -/
def total : K := c.moist * c.table + c.saturated * (c.depth - c.table)

/-- Water pressure. -/
def pore : K := c.water * (c.depth - c.table)

/-- Stress carried by the grains. -/
def effective : K := c.moist * c.table + (c.saturated - c.water) * (c.depth - c.table)

/-- Total stress minus water pressure. -/
theorem effective_eq : c.effective = c.total - c.pore := by
  unfold effective total pore
  ring

/-- **A rising water table takes stress away from the grains**, if moist soil weighs more than the
saturated soil under water. -/
theorem effective_anti [LinearOrder K] [IsStrictOrderedRing K]
    (h : c.saturated - c.water ≤ c.moist) {t : K} (ht : t ≤ c.table) :
    ({ c with table := t } : Column K).effective ≤ c.effective := by
  have := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)
  unfold effective
  simp only
  linarith

end Column

/-- **Critical gradient**: under an upward gradient `i` the stress on the grains at the depth `z`,
`(saturated - water) z - water i z`, is positive exactly when `i` is below
`(saturated - water) / water`. -/
theorem boiling_iff [LinearOrder K] [IsStrictOrderedRing K] {saturated water i z : K}
    (hw : 0 < water) (hz : 0 < z) :
    0 < (saturated - water) * z - water * i * z ↔ i < (saturated - water) / water := by
  rw [lt_div_iff₀ hw, ← sub_mul, mul_pos_iff_of_pos_right hz, sub_pos, mul_comm]

end Geotech

end Englib
