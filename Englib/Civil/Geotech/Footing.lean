/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What the ground can carry, and how far it sinks

## Main definitions

* `Geotech.compression`: how much a clay layer thins under a load (logarithmic law).
* `Geotech.Footing`, `Geotech.Footing.Check`: exact check of a rectangular footing.

## Main statements

* `Geotech.clay_iff`: clay of strength `c`: two zones can balance **exactly when the pressure is at
  most `p + 4 c`**.
* `Geotech.sand_iff`: sand: the same with `p / ka²`.
* `Geotech.compression_add`: loading in two stages sinks as much as at once.
* `Geotech.linear_pressure_le`, `no_uplift`: pressure under an off-centre load.
* `Geotech.Footing.settlement_le`: what the check proves.

## Implementation notes

`clay_iff` and `sand_iff` look only at two uniform zones, without the weight of the soil under the
footing. Such a balance is safe by the lower bound theorem of plasticity, which is not proved here;
it is also cautious (a better stress field gives `p + (2 + π) c` for clay). `p` is the pressure of
the soil beside the footing. The allowed pressure and the stiffness of the layers are evidence.

## Tags

footing, bearing capacity, settlement, kern, clay, sand
-/

open Finset

namespace Englib

namespace Geotech

/-- **Clay**: there is a side pressure `t` that keeps both zones within the strength `c`, exactly
when the footing pressure `q` is at most `p + 4 c`. -/
theorem clay_iff {p q c : ℝ} (hc : 0 ≤ c) (hpq : p ≤ q) :
    (∃ t, |q - t| ≤ 2 * c ∧ |t - p| ≤ 2 * c) ↔ q ≤ p + 4 * c := by
  constructor
  · rintro ⟨t, h1, h2⟩
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  · intro h
    refine ⟨(p + q) / 2, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- **Sand**: `k` is the active coefficient. Both zones hold (the smaller pressure is at least
`k` times the larger one) exactly when `q` is at most `p / k²`. -/
theorem sand_iff {p q k : ℝ} (hk : 0 < k) : (∃ t, k * q ≤ t ∧ k * t ≤ p) ↔ q ≤ p / k ^ 2 := by
  rw [le_div_iff₀ (pow_pos hk 2)]
  constructor
  · rintro ⟨t, h1, h2⟩
    have := mul_le_mul_of_nonneg_left h1 hk.le
    linarith [show q * k ^ 2 = k * (k * q) by ring]
  · intro h
    exact ⟨k * q, le_rfl, by linarith [show q * k ^ 2 = k * (k * q) by ring]⟩

/-- Thinning of a layer of thickness `H` when the stress of the grains goes from `s` to `t`;
`C` is measured on samples. -/
noncomputable def compression (H C s t : ℝ) : ℝ := H * C * Real.log (t / s)

/-- **In two stages or at once, the same.** -/
theorem compression_add {H C s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) :
    compression H C s t + compression H C t u = compression H C s u := by
  unfold compression
  rw [Real.log_div ht hs, Real.log_div hu ht, Real.log_div hu hs]
  ring

/-- More load, more thinning. -/
theorem compression_mono {H C s t u : ℝ} (hH : 0 ≤ H * C) (hs : 0 < s) (ht : 0 < t) (h : t ≤ u) :
    compression H C s t ≤ compression H C s u :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos ht hs) (div_le_div_of_nonneg_right h hs.le))
    hH

section Pressure

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Pressure at the distance `y` from the middle of a footing of width `B` and area `A`, under a
load `N` with the moment `M` (pressure assumed linear). -/
def linearPressure (N M A B y : K) : K := N / A + 12 * M * y / (A * B ^ 2)

/-- Largest pressure. -/
def peak (N M A B : K) : K := N / A + 6 * M / (A * B)

theorem abs_moment_part {M A B y : K} (hM : 0 ≤ M) (hA : 0 < A) (hB : 0 < B)
    (hy : |y| ≤ B / 2) : |12 * M * y / (A * B ^ 2)| ≤ 6 * M / (A * B) := by
  have hAB : 0 < A * B ^ 2 := mul_pos hA (pow_pos hB 2)
  rw [abs_div, abs_of_pos hAB, abs_mul, abs_of_nonneg (by linarith : (0 : K) ≤ 12 * M),
    div_le_iff₀ hAB]
  have e : 6 * M / (A * B) * (A * B ^ 2) = 12 * M * (B / 2) := by field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hy (by linarith)

/-- **The pressure is nowhere above the peak.** -/
theorem linear_pressure_le {N M A B y : K} (hM : 0 ≤ M) (hA : 0 < A) (hB : 0 < B)
    (hy : |y| ≤ B / 2) : linearPressure N M A B y ≤ peak N M A B := by
  have := (abs_le.mp (abs_moment_part hM hA hB hy)).2
  unfold linearPressure peak
  linarith

/-- **No uplift**: the soil is pressed everywhere if the load acts in the middle third
(`6 M ≤ N B`). -/
theorem no_uplift {N M A B y : K} (hM : 0 ≤ M) (hA : 0 < A) (hB : 0 < B) (hy : |y| ≤ B / 2)
    (h : 6 * M ≤ N * B) : 0 ≤ linearPressure N M A B y := by
  have h1 := (abs_le.mp (abs_moment_part hM hA hB hy)).1
  have h2 : 6 * M / (A * B) ≤ N / A := by
    rw [div_le_div_iff₀ (mul_pos hA hB) hA]
    have := mul_le_mul_of_nonneg_right h hA.le
    linarith [show N * (A * B) = N * B * A by ring]
  unfold linearPressure
  linarith

end Pressure

/-- A rectangular footing on layers of soil, in consistent units. -/
structure Footing (n : ℕ) where
  /-- Width, in the direction of the moment. -/
  width : ℚ
  /-- Length. -/
  length : ℚ
  /-- Largest vertical load. -/
  load : ℚ
  /-- Largest moment. -/
  moment : ℚ
  /-- Largest allowed pressure. -/
  pressure : ℚ
  /-- Thickness of each layer. -/
  thickness : Fin n → ℚ
  /-- Lower bound of the stiffness of each layer (pressure per relative thinning). -/
  stiffness : Fin n → ℚ
  /-- Largest allowed settlement. -/
  settlement : ℚ

namespace Footing

variable {n : ℕ} (f : Footing n)

/-- Area. -/
def area : ℚ := f.width * f.length

/-- Largest pressure. -/
def top : ℚ := peak f.load f.moment f.area f.width

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < f.width ∧ 0 < f.length ∧ 0 ≤ f.load ∧ 0 ≤ f.moment ∧
    ∀ i, 0 ≤ f.thickness i ∧ 0 < f.stiffness i

instance decidableSound : Decidable f.Sound := by unfold Sound; infer_instance

/-- **Exact check**: middle third, pressure, settlement. -/
def Check : Prop :=
  f.Sound ∧ 6 * f.moment ≤ f.load * f.width ∧ f.top ≤ f.pressure ∧
    ∑ i, f.thickness i * f.top / f.stiffness i ≤ f.settlement

instance decidableCheck : Decidable f.Check := by unfold Check; infer_instance

variable {f}

/-- **The pressure is within the limit everywhere, and never negative.** -/
theorem pressure_mem (h : f.Check) {y : ℚ} (hy : |y| ≤ f.width / 2) :
    0 ≤ linearPressure f.load f.moment f.area f.width y ∧
      linearPressure f.load f.moment f.area f.width y ≤ f.pressure := by
  obtain ⟨⟨hB, hL, -, hM, -⟩, hk, hp, -⟩ := h
  have hA : 0 < f.area := mul_pos hB hL
  exact ⟨no_uplift hM hA hB hy hk, (linear_pressure_le hM hA hB hy).trans hp⟩

/-- **The settlement is within the limit**, for every added stress `q i` up to the largest pressure
of the footing, and every stiffness at least the stated one. -/
theorem settlement_le (h : f.Check) {q E : Fin n → ℚ} (hq0 : ∀ i, 0 ≤ q i)
    (hq : ∀ i, q i ≤ f.top) (hE : ∀ i, f.stiffness i ≤ E i) :
    ∑ i, f.thickness i * q i / E i ≤ f.settlement := by
  obtain ⟨⟨-, -, -, -, hl⟩, -, -, hs⟩ := h
  refine le_trans (sum_le_sum fun i _ => ?_) hs
  have hm := mul_le_mul_of_nonneg_left (hq i) (hl i).1
  exact div_le_div₀ ((mul_nonneg (hl i).1 (hq0 i)).trans hm) hm (hl i).2 (hE i)

end Footing

end Geotech

end Englib
