/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Point kinetics of a reactor

## Main definitions

* `Nuclear.Delayed`: groups of delayed neutron precursors.
* `Nuclear.Delayed.inhour`: reactivity that gives the inverse period `ω`.
* `Nuclear.reactivity`: linear feedback of power on reactivity.

## Main statements

* `Nuclear.Delayed.solves_power`, `solves_precursor`: at the reactivity
  `inhour ω`, `e^(ωt)` really solves the point kinetics equations.
* `Nuclear.Delayed.inhour_strictMonoOn`, `inhour_pos_iff`: more reactivity means a
  shorter period, and the power grows exactly when the reactivity is positive.
* `Nuclear.reactivity_neg_iff`: with a negative power coefficient, any power
  above equilibrium makes the reactivity negative: **the reactor corrects itself**.

## Implementation notes

One point: no space dependence. Constant generation time and delayed neutron
data, all parameters. Feedback is static and linear; its delay and dynamic
stability are not covered. Only the slow root `ω > −λ_i` is studied.

## Tags

nuclear engineering, point kinetics, inhour equation, delayed neutrons, feedback
-/

namespace EngFacts

namespace Nuclear

/-- Delayed neutron data. -/
structure Delayed (ι : Type) where
  /-- Generation time `Λ`. -/
  Λ : ℝ
  /-- Delayed fractions `β_i`. -/
  β : ι → ℝ
  /-- Decay constants `λ_i`. -/
  decay : ι → ℝ
  /-- The generation time is positive. -/
  Λ_pos : 0 < Λ
  /-- Fractions are not negative. -/
  β_nonneg : ∀ i, 0 ≤ β i
  /-- Precursors decay. -/
  decay_pos : ∀ i, 0 < decay i

namespace Delayed

variable {ι : Type} [Fintype ι] (D : Delayed ι)

/-- Total delayed fraction `β`. -/
noncomputable def total : ℝ := ∑ i, D.β i

/-- Inhour equation: `ρ = Λ ω + Σ β_i ω / (ω + λ_i)`. -/
noncomputable def inhour (ω : ℝ) : ℝ := D.Λ * ω + ∑ i, D.β i * (ω / (ω + D.decay i))

/-- Precursors that go with `n = e^(ωt)`. -/
noncomputable def precursor (ω : ℝ) (i : ι) (t : ℝ) : ℝ :=
  D.β i / (D.Λ * (ω + D.decay i)) * Real.exp (ω * t)

omit [Fintype ι] in
private theorem hasDerivAt_exp (a ω t : ℝ) :
    HasDerivAt (fun t => a * Real.exp (ω * t)) (a * (ω * Real.exp (ω * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul ω).exp).const_mul a
  convert h using 1
  ring

omit [Fintype ι] in
/-- `C_i' = β_i n / Λ − λ_i C_i`. -/
theorem solves_precursor {ω : ℝ} (i : ι) (hω : 0 < ω + D.decay i) (t : ℝ) :
    HasDerivAt (D.precursor ω i)
      (D.β i / D.Λ * Real.exp (ω * t) - D.decay i * D.precursor ω i t) t := by
  have h := hasDerivAt_exp (D.β i / (D.Λ * (ω + D.decay i))) ω t
  have e : D.β i / D.Λ * Real.exp (ω * t) - D.decay i * D.precursor ω i t =
      D.β i / (D.Λ * (ω + D.decay i)) * (ω * Real.exp (ω * t)) := by
    have := D.Λ_pos.ne'
    have := hω.ne'
    unfold precursor
    field_simp
    ring
  rw [e]
  exact h

/-- `n' = (ρ − β) n / Λ + Σ λ_i C_i` at the reactivity `ρ = inhour ω`. -/
theorem solves_power {ω : ℝ} (hω : ∀ i, 0 < ω + D.decay i) (t : ℝ) :
    HasDerivAt (fun t => Real.exp (ω * t))
      ((D.inhour ω - D.total) / D.Λ * Real.exp (ω * t) +
        ∑ i, D.decay i * D.precursor ω i t) t := by
  have h := hasDerivAt_exp 1 ω t
  simp only [one_mul] at h
  convert h using 1
  have hΛ := D.Λ_pos.ne'
  have e : ∑ i, D.decay i * D.precursor ω i t =
      (∑ i, D.β i * (D.decay i / (ω + D.decay i))) / D.Λ * Real.exp (ω * t) := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hω i).ne'
    simp only [precursor]
    field_simp
  have e2 : ∑ i, D.β i * (ω / (ω + D.decay i)) + ∑ i, D.β i * (D.decay i / (ω + D.decay i)) =
      D.total := by
    rw [total, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hω i).ne'
    field_simp
  have e3 : D.inhour ω - D.total = D.Λ * ω - ∑ i, D.β i * (D.decay i / (ω + D.decay i)) := by
    rw [inhour, ← e2]; ring
  rw [e, e3]
  field_simp
  ring

/-- The inhour function increases: more reactivity, shorter period. -/
theorem inhour_strictMonoOn : StrictMonoOn D.inhour {ω | ∀ i, 0 < ω + D.decay i} := by
  intro a ha b hb hab
  refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab D.Λ_pos)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (D.β_nonneg i))
  rw [div_le_div_iff₀ (ha i) (hb i)]
  nlinarith [mul_le_mul_of_nonneg_right hab.le (D.decay_pos i).le]

/-- No reactivity, steady power. -/
theorem inhour_zero : D.inhour 0 = 0 := by simp [inhour]

/-- **The power grows exactly when the reactivity is positive.** -/
theorem inhour_pos_iff {ω : ℝ} (hω : ∀ i, 0 < ω + D.decay i) : 0 < D.inhour ω ↔ 0 < ω := by
  have h := D.inhour_strictMonoOn.lt_iff_lt
    (show (0 : ℝ) ∈ {ω | ∀ i, 0 < ω + D.decay i} from fun i => by simpa using D.decay_pos i) hω
  rwa [inhour_zero] at h

/-- The growth rate is at most `ρ / Λ`: `Λ ω ≤ ρ`. -/
theorem growth_le {ω : ℝ} (hω : 0 ≤ ω) : D.Λ * ω ≤ D.inhour ω :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (D.β_nonneg i) (div_nonneg hω (add_nonneg hω (D.decay_pos i).le)))

/-- The growth rate is at least `(ρ − β) / Λ`: above prompt critical (`ρ > β`)
the prompt neutrons alone make the power grow. -/
theorem inhour_le {ω : ℝ} (hω : 0 ≤ ω) : D.inhour ω ≤ D.Λ * ω + D.total := by
  refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
  refine mul_le_of_le_one_right (D.β_nonneg i) ?_
  have := D.decay_pos i
  rw [div_le_one (by linarith)]
  linarith

end Delayed

/-- Reactivity at power `P`: external `ρ₀`, power coefficient `a`. -/
def reactivity (ρ₀ a P : ℝ) : ℝ := ρ₀ + a * P

/-- Power at which the reactivity vanishes. -/
noncomputable def equilibriumPower (ρ₀ a : ℝ) : ℝ := -ρ₀ / a

/-- **Self-correction**: with a negative power coefficient, the reactivity is
negative exactly above the equilibrium power. -/
theorem reactivity_neg_iff {ρ₀ a P : ℝ} (ha : a < 0) :
    reactivity ρ₀ a P < 0 ↔ equilibriumPower ρ₀ a < P := by
  rw [equilibriumPower, div_lt_iff_of_neg ha, reactivity]
  constructor <;> intro h <;> linarith

/-- And positive exactly below it. -/
theorem reactivity_pos_iff {ρ₀ a P : ℝ} (ha : a < 0) :
    0 < reactivity ρ₀ a P ↔ P < equilibriumPower ρ₀ a := by
  rw [equilibriumPower, lt_div_iff_of_neg ha, reactivity]
  constructor <;> intro h <;> linarith

end Nuclear

end EngFacts
