/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Mechanical.Nuclear.Validation

/-!
# Published benchmarks with their parameters: light water reactor rods

## Main definitions

* `Nuclear.rodTable`, `Nuclear.rodBenchmarks`: 25 critical experiments with the parameters
  that define the range of validity.

## Main statements

* `Nuclear.worstBias_rodBenchmarks`: the worst bias.
* `Nuclear.rod_refused_enrichment`: enrichment above all experiments is refused.

## Implementation notes

Selected by one rule, from 173: square lattice, aluminium tubes, no plate, wall, water
hole or other rod, and enrichment, pitch and water to fuel ratio the same in Tables 2.1
and 3.5. Case `P3926SL1` is kept although Table 3.5 gives it the wall letter `W`, not in its
key (Table 2.1: simple lattice); it is the worst case. Cases `P4267SL1` and `P4267SL2`:
Table 3.5 says no boron, as used here, Table 2.1 says borated.

**The report gives no measurement uncertainty**: `experimental` is a parameter, to be taken
from the report of each experiment. `coverage` multiplies the statistical deviation of
the calculation. Temperature is not in the tables, so it is not in the range: **hot
reactors, burnt fuel and other claddings must be ruled out, or justified, by evidence**.
Program and data are old (1997); results of another code are refused.

## References

* J. J. Lichtenwalter, S. M. Bowman, M. D. DeHart, C. M. Hopper, *Criticality Benchmark Guide
  for Light-Water-Reactor Fuel in Transportation and Storage Packages*, NUREG/CR-6361,
  ORNL/TM-13211, 1997, Tables 2.1 and 3.5 (public report)

## Tags

nuclear engineering, validation, benchmark, light water reactor, range of applicability
-/

namespace EngFacts

namespace Nuclear

/-- Case, calculated `k_eff` and standard deviation (`10⁻⁴`), uranium 235 (`10⁻²` percent),
energy of the average lethargy of fission (`10⁻⁶` eV), pitch (`10⁻³` cm), water to fuel volume
ratio (`10⁻³`), hydrogen to fissile ratio (`10⁻¹`), boron in water (ppm). -/
def rodTable : List (String × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [ ("ANS33SLG", 9964, 18, 474, 195652, 1350, 2302, 1384, 0),
    ("BW1273M", 9947, 14, 246, 525212, 1511, 1376, 1615, 1675),
    ("BW1484B1", 9973, 14, 246, 247151, 1636, 1841, 2161, 1037),
    ("BW1484B2", 9973, 12, 246, 193879, 1636, 1841, 2161, 769),
    ("BW1484B3", 9992, 14, 246, 146615, 1636, 1841, 2161, 143),
    ("BW1484SL", 9966, 16, 246, 137530, 1636, 1841, 2161, 0),
    ("EPRU65", 9977, 18, 235, 258691, 1562, 1196, 1636, 0),
    ("EPRU65B", 9985, 18, 235, 315549, 1562, 1196, 1636, 463),
    ("EPRU75", 9974, 16, 235, 113352, 1905, 2408, 3294, 0),
    ("EPRU75B", 10023, 11, 235, 143515, 1905, 2408, 3294, 568),
    ("EPRU87", 9986, 14, 235, 82692, 2210, 3687, 5042, 0),
    ("EPRU87B", 9985, 14, 235, 92090, 2210, 3687, 5042, 286),
    ("NSE71SQ", 10014, 17, 474, 243524, 1260, 1823, 1100, 0),
    ("P2438SLG", 9997, 12, 235, 94440, 2032, 2918, 3987, 0),
    ("P2827SLG", 9948, 15, 235, 94400, 2032, 2918, 3987, 0),
    ("P3314SLG", 9982, 17, 431, 235686, 1892, 1600, 1054, 0),
    ("P3926SL1", 9942, 15, 235, 159108, 1684, 1600, 2186, 0),
    ("P3926SL2", 9990, 19, 431, 279386, 1892, 1600, 1054, 0),
    ("P4267B1", 9969, 15, 431, 548827, 1890, 1590, 1051, 2150),
    ("P4267B2", 10035, 13, 431, 608525, 1890, 1590, 1051, 2550),
    ("P4267B3", 10025, 15, 431, 794676, 1715, 1090, 719, 1030),
    ("P4267B4", 9993, 16, 431, 955273, 1715, 1090, 719, 1820),
    ("P4267B5", 10031, 14, 431, 1128030, 1715, 1090, 719, 2550),
    ("P4267SL1", 9974, 18, 431, 291929, 1890, 1590, 1051, 0),
    ("P4267SL2", 9993, 17, 431, 543594, 1715, 1090, 719, 0)]

/-- Program and data used. -/
def rodCode : Code := ⟨"KENO V.a, SCALE 4.3", "44-group ENDF/B-V"⟩

/-- The benchmarks. A critical experiment has `k_eff = 1`. -/
def rodBenchmarks (experimental coverage : ℚ) : List Benchmark :=
  rodTable.map fun (_, k, s, e, f, p, w, h, b) =>
    ⟨1, experimental + coverage * (s / 10000), k / 10000,
      [("enrichment", e / 100), ("fissionEnergy", f / 1000000), ("pitch", p / 1000),
        ("waterToFuel", w / 1000), ("hydrogenToFissile", h / 10), ("boron", b)]⟩

/-- The code validated on them. -/
def rodValidation (experimental coverage : ℚ) : ValidatedCode :=
  ⟨rodCode, rodBenchmarks experimental coverage⟩

/-- All selected cases. -/
theorem length_rodBenchmarks (u c : ℚ) : (rodBenchmarks u c).length = 25 := by
  simp [rodBenchmarks, rodTable]

/-- The worst deviation, with two standard deviations and **without** the unpublished
measurement uncertainty. -/
theorem worstBias_rodBenchmarks : worstBias (rodBenchmarks 0 2) = 88 / 10000 := by
  decide +kernel

/-- **Refused**: enrichment above every experiment. -/
theorem rod_refused_enrichment {u c : ℚ} {a : Application} {e : ℚ}
    (he : ("enrichment", e) ∈ a.parameters) (h : 474 / 100 < e) :
    ¬ a.InRange (rodValidation u c) := by
  rintro ⟨-, hr⟩
  refine Validity.not_inHull_of_gt he (fun t ht y hy n => ?_) hr
  have key : ∀ t ∈ (rodBenchmarks 0 0).map Benchmark.parameters, ∀ y ∈ t,
      y.1 = "enrichment" → y.2 ≤ 474 / 100 := by decide +kernel
  have e0 : (rodBenchmarks u c).map Benchmark.parameters =
      (rodBenchmarks 0 0).map Benchmark.parameters := by
    simp [rodBenchmarks, Function.comp_def]
  exact (key t (e0 ▸ ht) y hy n).trans_lt h

end Nuclear

end EngFacts
