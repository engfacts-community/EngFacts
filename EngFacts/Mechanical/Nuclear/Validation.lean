/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Core.Validity
import EngFacts.Mechanical.Nuclear.CriticalitySafety

/-!
# Validation of a code against benchmark experiments

## Main definitions

* `Nuclear.Benchmark`: measured and calculated `k_eff` of an experiment.
* `Nuclear.Application.InRange`: same code and data, parameters within the benchmarks.
* `Nuclear.worstBias`: largest deviation, measurement uncertainty included.

## Main statements

* `Nuclear.Benchmark.error_le`: the code error on each benchmark is bounded.
* `Nuclear.Application.keffTrue_lt_one`: calculation, bias and margin below `1`, so
  the configuration is subcritical; **it needs a proof of `Application.InRange`**.

## Implementation notes

No statistics: the worst case over the benchmarks. That an application
behaves like the benchmarks **inside the range** (`hrep`) is a physical claim,
established by evidence (similarity of materials, spectrum, geometry). Outside the
range the theorem does not apply and the checker refuses.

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
  /-- Parameters of the experiment that define the range of validity. -/
  parameters : Validity.Point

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

/-- A calculation tool: program and nuclear data, with versions. -/
structure Code where
  /-- Program and version. -/
  program : String
  /-- Nuclear data library. -/
  library : String
  deriving DecidableEq, Repr

/-- A code with its benchmarks. -/
structure ValidatedCode where
  /-- The tool. -/
  code : Code
  /-- The experiments calculated with it. -/
  benchmarks : List Benchmark

/-- A calculation to be accepted. -/
structure Application where
  /-- The tool used. -/
  code : Code
  /-- Parameters, the same ones as those of the benchmarks. -/
  parameters : Validity.Point
  /-- The calculated configuration. -/
  config : Configuration

/-- **In range**: same tool, and every parameter between two benchmarks. -/
def Application.InRange (a : Application) (v : ValidatedCode) : Prop :=
  a.code = v.code ∧ Validity.InHull (v.benchmarks.map Benchmark.parameters) a.parameters

instance (a : Application) (v : ValidatedCode) : Decidable (a.InRange v) := by
  unfold Application.InRange; infer_instance

/-- Exact check: in range, the uncertainty covers the worst bias, margin kept. -/
def Application.Check (a : Application) (v : ValidatedCode) : Prop :=
  a.InRange v ∧ worstBias v.benchmarks ≤ a.config.uncertainty ∧ a.config.Below

instance Application.decidableCheck (a : Application) (v : ValidatedCode) :
    Decidable (a.Check v) := by
  unfold Application.Check; infer_instance

/-- **Validated subcriticality, inside the range only.** `hrep` is the evidence: in range,
the code errs no more than on the benchmarks. Nothing is assumed outside. -/
theorem Application.keffTrue_lt_one {a : Application} {v : ValidatedCode} (h : a.Check v)
    (hrep : a.InRange v → a.config.keffTrue - a.config.keffCalc ≤ worstBias v.benchmarks) :
    a.config.keffTrue < 1 := by
  obtain ⟨hr, hu, hc⟩ := h
  have h0 := hrep hr
  have h1 : ((a.config.keffCalc + a.config.uncertainty : ℚ) : ℝ) ≤
      ((1 - a.config.margin : ℚ) : ℝ) := by exact_mod_cast hc.2
  have h2 : (0 : ℝ) < a.config.margin := by exact_mod_cast hc.1
  have h3 : (worstBias v.benchmarks : ℝ) ≤ a.config.uncertainty := by exact_mod_cast hu
  push_cast at h1
  linarith

/-- A program or library other than the validated one is refused. -/
theorem Application.not_check_of_code_ne {a : Application} {v : ValidatedCode}
    (h : a.code ≠ v.code) : ¬ a.Check v := fun hc => h hc.1.1

end Nuclear

end EngFacts
