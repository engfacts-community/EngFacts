/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Mechanical.Nuclear.Validation

/-!
# Published benchmarks with their parameters: uranium rods in water

## Main definitions

* `Nuclear.lct078Table`, `Nuclear.lct096Table`: 34 critical experiments on two lattices.
* `Nuclear.latticeBenchmarks`: with the parameters that define the range of validity.

## Main statements

* `Nuclear.worstBias_latticeBenchmarks`: the worst bias.
* `Nuclear.lattice_refused_enrichment`, `Nuclear.lattice_refused_pitch`: outside the
  range, nothing is accepted.

## Implementation notes

Seven Percent Critical Experiment, Sandia. The range is **narrow on purpose**: one
enrichment, one pellet, fresh fuel in aluminium tubes at 25 °C, no added boron, and two
pitches only (a pitch between them is an interpolation). A power reactor is outside.
Material, spectrum, burnup and geometry of the array are not numbers here: that they are
similar is evidence.

Published uncertainties are standard deviations. A bound is `coverage` times the
experimental one plus the statistical one; `coverage` is a parameter, and no multiple of
a standard deviation is a certain bound. Dimensions are nominal. The first report calls its
Table 46 "Eleven Cases" but it lists fifteen, as the text says.

## References

* G. A. Harms, *LEU-COMP-THERM-078*, SAND2013-1646P, Sandia National Laboratories, 2013,
  Tables 46 and 47 (draft)
* G. A. Harms, *LEU-COMP-THERM-096*, SAND2015-7734R, Sandia National Laboratories, 2015,
  Tables 43 and 44

## Tags

nuclear engineering, validation, benchmark, lattice, range of applicability, k_eff
-/

namespace EngFacts

namespace Nuclear

/-- Pitch 0.854964 cm. Measured `k_eff`, its standard uncertainty, calculated `k_eff`, its
standard deviation, in units of `10⁻⁵`. -/
def lct078Table : List (ℤ × ℤ × ℤ × ℤ) :=
  [ (99950, 100, 99740, 20),
    (99990, 100, 99840, 20),
    (99900, 100, 99710, 20),
    (99860, 100, 99670, 20),
    (99800, 100, 99650, 20),
    (99740, 100, 99580, 20),
    (99940, 100, 99760, 20),
    (99870, 100, 99690, 20),
    (99780, 100, 99590, 20),
    (99690, 100, 99500, 20),
    (99940, 100, 99770, 20),
    (99930, 100, 99750, 20),
    (99930, 100, 99720, 20),
    (99910, 100, 99700, 20),
    (99960, 100, 99840, 20)]

/-- Pitch 0.8001 cm, in the same units. -/
def lct096Table : List (ℤ × ℤ × ℤ × ℤ) :=
  [ (99985, 95, 99788, 20),
    (99994, 95, 99824, 18),
    (99988, 93, 99941, 22),
    (99985, 95, 99777, 23),
    (99987, 95, 99820, 20),
    (99981, 92, 99746, 21),
    (99986, 92, 99740, 17),
    (99987, 92, 99747, 27),
    (99994, 92, 99787, 23),
    (99988, 92, 99727, 22),
    (99997, 96, 99825, 19),
    (100000, 96, 99761, 21),
    (99990, 96, 99808, 19),
    (99993, 96, 99750, 19),
    (99991, 96, 99776, 20),
    (99993, 96, 99804, 23),
    (99991, 96, 99869, 22),
    (99994, 96, 99821, 20),
    (99987, 96, 99837, 20)]

/-- Program and data used for both tables. -/
def latticeCode : Code := ⟨"KENO V.a, SCALE 6.1", "ENDF/B-VII.0 continuous energy"⟩

/-- Parameters of a lattice: percent of uranium 235, pellet diameter and pitch in cm,
temperature in °C, boron added to the water in ppm. -/
def latticePoint (pitch : ℚ) : Validity.Point :=
  [("enrichment", 690 / 100), ("pelletDiameter", 52578 / 100000), ("pitch", pitch),
    ("temperature", 25), ("boron", 0)]

/-- One row of a table as a benchmark. -/
def latticeBenchmark (coverage pitch : ℚ) (r : ℤ × ℤ × ℤ × ℤ) : Benchmark :=
  ⟨r.1 / 100000, coverage * ((r.2.1 + r.2.2.2) / 100000), r.2.2.1 / 100000, latticePoint pitch⟩

/-- The 34 benchmarks. -/
def latticeBenchmarks (coverage : ℚ) : List Benchmark :=
  lct078Table.map (latticeBenchmark coverage (854964 / 1000000)) ++
    lct096Table.map (latticeBenchmark coverage (8001 / 10000))

/-- The code validated on them. -/
def latticeValidation (coverage : ℚ) : ValidatedCode := ⟨latticeCode, latticeBenchmarks coverage⟩

/-- The worst deviation, with two standard deviations. -/
theorem worstBias_latticeBenchmarks : worstBias (latticeBenchmarks 2) = 489 / 100000 := by
  decide +kernel

private theorem mem_parameters {coverage : ℚ} {t : Validity.Point}
    (ht : t ∈ (latticeBenchmarks coverage).map Benchmark.parameters) :
    t = latticePoint (854964 / 1000000) ∨ t = latticePoint (8001 / 10000) := by
  simp only [latticeBenchmarks, List.map_append, List.map_map, List.mem_append, List.mem_map,
    Function.comp_apply, latticeBenchmark] at ht
  rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Refused**: any other enrichment, at any coverage. -/
theorem lattice_refused_enrichment {coverage : ℚ} {a : Application} {e : ℚ}
    (he : ("enrichment", e) ∈ a.parameters) (h : e ≠ 690 / 100) :
    ¬ a.InRange (latticeValidation coverage) := by
  have key : ∀ t ∈ (latticeBenchmarks coverage).map Benchmark.parameters, ∀ y ∈ t,
      y.1 = "enrichment" → y.2 = 690 / 100 := by
    intro t ht y hy hn
    rcases mem_parameters ht with rfl | rfl <;>
      (simp only [latticePoint, List.mem_cons, List.not_mem_nil, or_false] at hy
       rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp_all)
  rintro ⟨-, hr⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact Validity.not_inHull_of_lt he (fun t ht y hy n => by rw [key t ht y hy n]; exact h) hr
  · exact Validity.not_inHull_of_gt he (fun t ht y hy n => by rw [key t ht y hy n]; exact h) hr

/-- **Refused**: a pitch wider than both lattices. -/
theorem lattice_refused_pitch {coverage : ℚ} {a : Application} {p : ℚ}
    (hp : ("pitch", p) ∈ a.parameters) (h : 854964 / 1000000 < p) :
    ¬ a.InRange (latticeValidation coverage) := by
  rintro ⟨-, hr⟩
  refine Validity.not_inHull_of_gt hp (fun t ht y hy n => ?_) hr
  have : y.2 ≤ 854964 / 1000000 := by
    rcases mem_parameters ht with rfl | rfl <;>
      (simp only [latticePoint, List.mem_cons, List.not_mem_nil, or_false] at hy
       rcases hy with rfl | rfl | rfl | rfl | rfl <;> first | (simp at n; done) | norm_num)
  exact this.trans_lt h

end Nuclear

end EngFacts
