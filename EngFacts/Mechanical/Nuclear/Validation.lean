/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Mechanical.Nuclear.CriticalitySafety

/-!
# Validation of a code against benchmark experiments

## Main definitions

* `Nuclear.Benchmark`: measured and calculated `k_eff` of an experiment.
* `Nuclear.worstBias`: largest deviation, measurement uncertainty included.

## Main statements

* `Nuclear.Benchmark.error_le`: the code error on each benchmark is bounded.
* `Nuclear.Configuration.keffTrue_lt_one`: calculation, bias and margin below
  `1`, so the configuration is subcritical, **if** the benchmarks represent it.

## Implementation notes

No statistics: the worst case over the benchmarks. That an application
behaves like the benchmarks (`hrep`) is a physical claim, established by
evidence (similarity of materials, spectrum, geometry), never by Lean.

## Tags

nuclear engineering, verification and validation, benchmark, bias, k_eff
-/

namespace EngFacts

namespace Nuclear

/-- A critical or subcritical experiment and its calculation. -/
structure Benchmark where
  /-- Measured `k_eff`. -/
  measured : ℚ
  /-- Bound of the measurement error. -/
  uncertainty : ℚ
  /-- Calculated `k_eff`. -/
  calculated : ℚ

/-- Bound of the code error on this benchmark. -/
def Benchmark.bound (b : Benchmark) : ℚ := |b.calculated - b.measured| + b.uncertainty

/-- The code error is within the bound if the measurement error is. -/
theorem Benchmark.error_le (b : Benchmark) {k : ℝ} (h : |(b.measured : ℝ) - k| ≤ b.uncertainty) :
    |(b.calculated : ℝ) - k| ≤ b.bound := by
  have h1 := abs_sub_le (b.calculated : ℝ) b.measured k
  simp only [bound]
  push_cast
  linarith

/-- Largest bound over the benchmarks (`0` without any). -/
def worstBias (l : List Benchmark) : ℚ := l.foldr (fun b m => max b.bound m) 0

/-- Every benchmark is within the worst bias. -/
theorem le_worstBias {l : List Benchmark} {b : Benchmark} (h : b ∈ l) :
    b.bound ≤ worstBias l := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **Validated subcriticality.** `hrep`: the code errs no more on this
configuration than on the benchmarks. -/
theorem Configuration.keffTrue_lt_one {c : Configuration} {l : List Benchmark} (hc : c.Below)
    (hu : worstBias l ≤ c.uncertainty)
    (hrep : c.keffTrue - c.keffCalc ≤ worstBias l) : c.keffTrue < 1 := by
  have h1 : ((c.keffCalc + c.uncertainty : ℚ) : ℝ) ≤ ((1 - c.margin : ℚ) : ℝ) := by
    exact_mod_cast hc.2
  have h2 : (0 : ℝ) < c.margin := by exact_mod_cast hc.1
  have h3 : (worstBias l : ℝ) ≤ c.uncertainty := by exact_mod_cast hu
  push_cast at h1
  linarith

end Nuclear

end EngFacts
