/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Rat.Cast.Order
import EngFacts.Mechanical.Vibration.Linear

/-!
# Forced harmonic vibration: steady-state response and amplitude bounds

Under a harmonic load `F cos(Ω t)`, a linear system `M ẍ + C ẋ + K x = F cos(Ω t)`
has the steady-state response `x(t) = cos(Ω t) a + sin(Ω t) b` whenever

* `(K − Ω² M) a + Ω C b = F` and
* `(K − Ω² M) b − Ω C a = 0`.

These are linear equations in `a`, `b`, so for rational data the
steady-state amplitudes are rational and a certificate can give them
exactly. Lean then proves that `x` solves the equation of motion at every
real time, and bounds every displacement component: `|x i (t)| ≤ A i`
whenever `a i ² + b i ² ≤ A i ²`. This is the check behind vibration limits
for machine foundations, floors under rhythmic loads, or equipment
supports.

## Main definitions

* `LinearVibration.IsForcedSolution`: `M ẍ + C ẋ + K x = cos(Ω t) F` along `x`.
* `LinearVibration.harmonic a b Ω t = cos(Ω t) a + sin(Ω t) b`.
* `LinearVibration.HarmonicCert`, `HarmonicCert.Valid` (decidable over `ℚ`).

## Main statements

* `HarmonicCert.Valid.isForcedSolution`: the harmonic response solves the
  forced equation of motion (over `ℝ`).
* `HarmonicCert.Valid.abs_le`: `|x i (t)| ≤ A i` for all `t`.
* `HarmonicCert.Valid.map_rat`: a certificate checked over `ℚ` holds over `ℝ`.
* `IsForcedSolution.sub`: two forced solutions differ by a free vibration,
  whose energy never increases (`LinearVibration.energy_antitone`): with
  dissipative damping, every response approaches the steady state in energy.

## Implementation notes

Linear, viscously damped model with exact matrices, a single harmonic load
and its steady state. Not covered: transients (except through
`IsForcedSolution.sub`), several frequencies, nonlinear behaviour, and the
accuracy of the model with respect to the real structure.

## References

* [R. W. Clough and J. Penzien, *Dynamics of structures*][clough1993dynamics]

## Tags

forced vibration, harmonic response, steady state, amplitude, resonance
-/

open Matrix Real

namespace EngFacts

namespace LinearVibration

variable {σ : Type} [Fintype σ]

/-- `x` (with velocity `v`) solves `M ẍ + C ẋ + K x = cos(Ω t) F`. -/
def IsForcedSolution (S : LinearVibration σ ℝ) (F : σ → ℝ) (Ω : ℝ) (x v : ℝ → σ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧
    ∃ a, HasDerivAt v a t ∧ S.M *ᵥ a + S.C *ᵥ v t + S.K *ᵥ x t = cos (Ω * t) • F

/-- The harmonic response `cos(Ω t) a + sin(Ω t) b`. -/
noncomputable def harmonic (a b : σ → ℝ) (Ω t : ℝ) : σ → ℝ := cos (Ω * t) • a + sin (Ω * t) • b

/-- Its velocity `Ω (−sin(Ω t) a + cos(Ω t) b)`. -/
noncomputable def harmonicVel (a b : σ → ℝ) (Ω t : ℝ) : σ → ℝ :=
  Ω • (-sin (Ω * t) • a + cos (Ω * t) • b)

omit [Fintype σ] in
theorem hasDerivAt_harmonic [Finite σ] (a b : σ → ℝ) (Ω t : ℝ) :
    HasDerivAt (harmonic a b Ω) (harmonicVel a b Ω t) t := by
  have := Fintype.ofFinite σ
  have hc : HasDerivAt (fun t => cos (Ω * t)) (-sin (Ω * t) * Ω) t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).cos
  have hs : HasDerivAt (fun t => sin (Ω * t)) (cos (Ω * t) * Ω) t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sin
  unfold harmonic
  refine ((hc.smul_const a).add (hs.smul_const b)).congr_deriv ?_
  ext i
  simp [harmonicVel, smul_eq_mul]
  ring

omit [Fintype σ] in
theorem hasDerivAt_harmonicVel [Finite σ] (a b : σ → ℝ) (Ω t : ℝ) :
    HasDerivAt (harmonicVel a b Ω) (-(Ω ^ 2) • harmonic a b Ω t) t := by
  have := Fintype.ofFinite σ
  have hc : HasDerivAt (fun t => cos (Ω * t)) (-sin (Ω * t) * Ω) t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).cos
  have hs : HasDerivAt (fun t => sin (Ω * t)) (cos (Ω * t) * Ω) t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sin
  unfold harmonicVel
  refine (((hs.neg.smul_const a).add (hc.smul_const b)).const_smul Ω).congr_deriv ?_
  ext i
  simp [harmonic, smul_eq_mul]
  ring

/-- A harmonic steady-state certificate: load `F`, circular frequency `Ω`,
amplitudes `a`, `b` and componentwise bounds `A`. -/
structure HarmonicCert (σ K : Type) where
  /-- Load amplitude vector. -/
  F : σ → K
  /-- Excitation circular frequency. -/
  Ω : K
  /-- Cosine amplitudes. -/
  a : σ → K
  /-- Sine amplitudes. -/
  b : σ → K
  /-- Claimed bound on each displacement amplitude. -/
  A : σ → K

namespace HarmonicCert

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The steady-state equations hold and `a i² + b i² ≤ A i²`, `A i ≥ 0`. -/
def Valid (S : LinearVibration σ K) (c : HarmonicCert σ K) : Prop :=
  (S.K - c.Ω ^ 2 • S.M) *ᵥ c.a + c.Ω • (S.C *ᵥ c.b) = c.F ∧
    (S.K - c.Ω ^ 2 • S.M) *ᵥ c.b - c.Ω • (S.C *ᵥ c.a) = 0 ∧
    ∀ i, 0 ≤ c.A i ∧ c.a i ^ 2 + c.b i ^ 2 ≤ c.A i ^ 2

instance (S : LinearVibration σ K) (c : HarmonicCert σ K) :
    Decidable (c.Valid S) := by
  unfold Valid; infer_instance

section Real

variable {S : LinearVibration σ ℝ} {c : HarmonicCert σ ℝ}

/-- **Steady state**: the harmonic response solves the forced equation of
motion at every time. -/
theorem Valid.isForcedSolution (h : c.Valid S) :
    S.IsForcedSolution c.F c.Ω (harmonic c.a c.b c.Ω) (harmonicVel c.a c.b c.Ω) := by
  intro t
  refine ⟨hasDerivAt_harmonic _ _ _ t, _, hasDerivAt_harmonicVel _ _ _ t, ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have e1 := congrArg (fun w => cos (c.Ω * t) • w) h1
  have e2 := congrArg (fun w => sin (c.Ω * t) • w) h2
  simp only [sub_mulVec, smul_mulVec, smul_sub, smul_add, smul_zero] at e1 e2
  simp only [harmonic, harmonicVel, mulVec_add, mulVec_smul, smul_add]
  ext i
  have e1i := congrFun e1 i
  have e2i := congrFun e2 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    at e1i e2i ⊢
  linear_combination e1i + e2i

/-- **Amplitude bound**: `|x i (t)| ≤ A i` at every time. -/
theorem Valid.abs_le (h : c.Valid S) (t : ℝ) (i : σ) : |harmonic c.a c.b c.Ω t i| ≤ c.A i := by
  obtain ⟨-, -, hA⟩ := h
  obtain ⟨hA0, hab⟩ := hA i
  simp only [harmonic, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply abs_le_of_sq_le_sq _ hA0
  have hcs := sin_sq_add_cos_sq (c.Ω * t)
  nlinarith [sq_nonneg (cos (c.Ω * t) * c.b i - sin (c.Ω * t) * c.a i)]

end Real

/-- A certificate checked over `ℚ` holds over `ℝ`. -/
theorem Valid.map_rat {S : LinearVibration σ ℚ} {c : HarmonicCert σ ℚ} (h : c.Valid S) :
    HarmonicCert.Valid ⟨S.M.map (Rat.cast : ℚ → ℝ), S.C.map Rat.cast, S.K.map Rat.cast⟩
      ⟨fun i => (c.F i : ℝ), c.Ω, fun i => (c.a i : ℝ), fun i => (c.b i : ℝ),
        fun i => (c.A i : ℝ)⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
  rotate_left 2
  · change (0 : ℝ) ≤ ((c.A i : ℚ) : ℝ)
    exact_mod_cast (h3 i).1
  · change ((c.a i : ℚ) : ℝ) ^ 2 + ((c.b i : ℚ) : ℝ) ^ 2 ≤ ((c.A i : ℚ) : ℝ) ^ 2
    exact_mod_cast (h3 i).2
  · funext i
    have := congrArg (fun w : σ → ℚ => (w i : ℝ)) h1
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.map_apply] at this ⊢
    push_cast at this
    exact this
  · funext i
    have := congrArg (fun w : σ → ℚ => (w i : ℝ)) h2
    simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.map_apply, Pi.zero_apply] at this ⊢
    push_cast at this
    exact this

end HarmonicCert

/-- Two forced solutions (same load) differ by a free vibration. -/
theorem IsForcedSolution.sub {S : LinearVibration σ ℝ} {F : σ → ℝ} {Ω : ℝ}
    {x₁ v₁ x₂ v₂ : ℝ → σ → ℝ} (h₁ : S.IsForcedSolution F Ω x₁ v₁)
    (h₂ : S.IsForcedSolution F Ω x₂ v₂) : S.IsSolution (x₁ - x₂) (v₁ - v₂) := by
  intro t
  obtain ⟨hx₁, a₁, hv₁, e₁⟩ := h₁ t
  obtain ⟨hx₂, a₂, hv₂, e₂⟩ := h₂ t
  refine ⟨hx₁.sub hx₂, a₁ - a₂, hv₁.sub hv₂, ?_⟩
  have e := congrArg₂ (· - ·) e₁ e₂
  simp only [sub_self] at e
  simp only [Pi.sub_apply, mulVec_sub]
  linear_combination e

end LinearVibration

end EngFacts
