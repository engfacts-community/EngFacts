/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Mechanical.Nuclear.Containment

/-!
# Containment model against a published test series

## Main definitions

* `Nuclear.cvtrTests`: three steam tests of a real containment building.
* `Nuclear.cvtrRange`: their range, for `Containment.Check`.

## Main statements

* `Nuclear.cvtr_overestimates`: for the three tests the model never gives less than the
  measured peak, at any final temperature not below the initial one.
* `Nuclear.cvtr_refused_volume`: **a building of another volume is refused**.

## Implementation notes

Carolinas Virginia Tube Reactor, tests 3, 4 and 5. Steam mass is the total flow, and
pressure the peak above atmosphere. The air is taken at atmospheric pressure at the start
(the bound is larger otherwise). The model ignores the steam that condenses on the walls,
so it overestimates. The building is about ten times smaller than that of a large
reactor, so large reactors are outside the range: they need tests of their own size.

## References

* R. C. Schmitt, G. E. Bingham, J. A. Norberg, *Simulated Design Basis Accident Tests of
  the Carolinas Virginia Tube Reactor Containment, Final Report*, IN-1403, Idaho Nuclear
  Corporation, Table I and section on pressure history (public report)

## Tags

containment, steam release, validation, test data, range of validity
-/

namespace EngFacts

namespace Nuclear

/-- Pounds to kilograms (exact). -/
def kgPerLb : ℚ := 45359237 / 100000000

/-- Cubic feet to cubic metres (exact). -/
def m3PerFt3 : ℚ := (3048 / 10000) ^ 3

/-- Pounds per square inch to pascals (exact: standard gravity, inch of 0.0254 m). -/
def paPerPsi : ℚ := kgPerLb * (980665 / 100000) / (254 / 10000) ^ 2

/-- Gas constant of steam, J/(kg K): molar gas constant over the molar mass of water
(0.018015 kg/mol). -/
def steamGasConstant : ℚ := (831446261815324 / 100000000000000) / (18015 / 1000000)

/-- Free volume of the building, m³ (226 920 ft³). -/
def cvtrVolume : ℚ := 226920 * m3PerFt3

/-- Steam (lb) and measured peak above atmosphere (psi) of tests 3, 4 and 5. -/
def cvtrTests : List (ℚ × ℚ) := [(16525, 179 / 10), (17341, 185 / 10), (16376, 184 / 10)]

/-- Building with air at pressure `p` (Pa) and temperature `T₀` (K). -/
def cvtr (p T₀ : ℚ) : Containment := ⟨cvtrVolume, p, T₀, steamGasConstant⟩

/-- The range of the tests: volume (m³) and steam mass (kg). -/
def cvtrRange : List Validity.Point :=
  cvtrTests.map fun t => [("volume", cvtrVolume), ("steam", t.1 * kgPerLb)]

/-- **The model never gives less than measured**: for each test, at any temperature
`T ≥ T₀` with `T₀` at least the freezing point of water. -/
theorem cvtr_overestimates {p T₀ T : ℚ} (hp : 0 ≤ p) (h0 : 27315 / 100 ≤ T₀) (hT : T₀ ≤ T) :
    ∀ t ∈ cvtrTests, p + t.2 * paPerPsi ≤ (cvtr p T₀).pressure (t.1 * kgPerLb) T := by
  intro t ht
  have hT0 : 0 < T₀ := lt_of_lt_of_le (by norm_num) h0
  have hair : p ≤ p * T / T₀ := by
    rw [le_div_iff₀ hT0]
    exact mul_le_mul_of_nonneg_left hT hp
  have key : ∀ t ∈ cvtrTests, 0 ≤ t.1 * kgPerLb * steamGasConstant / cvtrVolume ∧
      t.2 * paPerPsi ≤ t.1 * kgPerLb * steamGasConstant / cvtrVolume * (27315 / 100) := by
    decide +kernel
  obtain ⟨h1, h2⟩ := key t ht
  have h3 := mul_le_mul_of_nonneg_left (h0.trans hT) h1
  have e : t.1 * kgPerLb * steamGasConstant * T / cvtrVolume =
      t.1 * kgPerLb * steamGasConstant / cvtrVolume * T := by ring
  simp only [Containment.pressure, cvtr]
  rw [e]
  linarith

/-- **Refused**: a larger building. -/
theorem cvtr_refused_volume {use : Validity.Point} {V : ℚ} (hV : ("volume", V) ∈ use)
    (h : cvtrVolume < V) : ¬ Validity.InHull cvtrRange use := by
  refine Validity.not_inHull_of_gt hV (fun t ht y hy n => ?_)
  have key : ∀ t ∈ cvtrRange, ∀ y ∈ t, y.1 = "volume" → y.2 ≤ cvtrVolume := by decide +kernel
  exact (key t ht y hy n).trans_lt h

end Nuclear

end EngFacts
