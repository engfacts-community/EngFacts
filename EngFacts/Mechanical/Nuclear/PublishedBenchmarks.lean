/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Mechanical.Nuclear.Validation
import Mathlib.Tactic.NormNum

/-!
# Published criticality benchmarks

Three classic critical experiments with their published `k_eff`, and the
values calculated by the Monte Carlo code TART with ENDF/B-VII.0 data.

## Main definitions

* `Nuclear.godiva`, `Nuclear.jezebel`, `Nuclear.jezebel23`, `Nuclear.fastBenchmarks`.

## Main statements

* `Nuclear.worstBias_fastBenchmarks`: the worst bias is exactly `217 / 100000`.

## Implementation notes

Small bare metal spheres with fast neutrons: **they do not represent a power
reactor**, whose neutrons are slowed by water. They show how a validation is
recorded and checked. The published uncertainty is used as a bound, as printed;
the report does not say how many standard deviations it covers. The calculated
values are the "expected" results with 10 billion histories; their statistical error, at
most `10⁻⁵`, is not added.

## References

* D. E. Cullen et al., *ENDF/B-VII.0 Data Testing for Three Fast Critical
  Assemblies*, UCRL-TR-233310, 2007, sections VIII and IX (public report)

## Tags

nuclear engineering, validation, benchmark, Godiva, Jezebel, k_eff
-/

namespace EngFacts

namespace Nuclear

/-- Godiva (HMF001-002). -/
def godiva : Benchmark := ⟨1, 1 / 1000, 100019 / 100000, []⟩

/-- Jezebel (PMF001-001). -/
def jezebel : Benchmark := ⟨1, 2 / 1000, 100010 / 100000, []⟩

/-- Jezebel-23 (UMF001-001). -/
def jezebel23 : Benchmark := ⟨1, 2 / 1000, 99983 / 100000, []⟩

/-- The three benchmarks. -/
def fastBenchmarks : List Benchmark := [godiva, jezebel, jezebel23]

/-- The worst deviation from the experiments, uncertainty included. -/
theorem worstBias_fastBenchmarks : worstBias fastBenchmarks = 217 / 100000 := by
  norm_num [worstBias, fastBenchmarks, godiva, jezebel, jezebel23, Benchmark.bound, abs_of_pos,
    abs_of_neg]

end Nuclear

end EngFacts
