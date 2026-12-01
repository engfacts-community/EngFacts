/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Vibration.Linear

/-!
# Natural-frequency certificates (JSON)

A `vibration-frequency` certificate claims that every natural circular
frequency `ω` of the undamped system `M ẍ + K x = 0` satisfies `ω² ≥ λ`
(so every natural frequency `f = ω / 2π` is at least `√λ / 2π`):

```json
{ "kind": "vibration-frequency", "M": [[...]], "K": [[...]],
  "lambda": {...}, "epsilon": {...},
  "L0": [[...]], "D0": [...], "L": [[...]], "D": [...] }
```

with `M − ε I = L0·diag(D0)·L0ᵀ`, `K − λ M = L·diag(D)·Lᵀ`, `D0, D ≥ 0`,
`ε > 0`, all exact rationals.

An optional `"trialVector"` `φ` (with `φᵀ M φ > 0`) adds the upper end of a
two-sided bound: the checker computes the Rayleigh quotient `μ = R(φ)` and
Lean proves `λ ≤ μ` and that every Rayleigh lower bound is at most `μ`. By
the classical Rayleigh–Ritz theorem (not formalised here), the smallest `ω²`
is the greatest Rayleigh lower bound, so `ω₁² ∈ [λ, μ]` and the fundamental
period `T₁ ∈ [2π/√μ, 2π/√λ]`.

## Main definitions

* `Cert.FrequencyLit`: the raw schema.
* `Cert.VerifiedFrequency`: the parsed system and certificate with a
  **proof** of `LinearVibration.FreqCert.Valid`.
* `Cert.verifyFrequencyJson`.

## Main statements

* `Cert.VerifiedFrequency.le_of_mode`: for every real mode
  `K φ = μ M φ`, `φ ≠ 0`, `λ ≤ μ`.
* `Cert.VerifiedFrequency.bound_le_upper`: with a trial vector, every
  Rayleigh lower bound (in particular `λ`) is at most the certified `μ`.

## Tags

certificate, natural frequency, vibration, JSON
-/

open Lean Matrix

namespace EngFacts.Cert

/-- Raw (untrusted) natural-frequency certificate. -/
structure FrequencyLit where
  /-- Must be `"vibration-frequency"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Claimed lower bound `λ` for every `ω²`. -/
  «lambda» : RatLit
  /-- `ε > 0` with `M ≽ ε I`. -/
  epsilon : RatLit
  /-- Factor of `M − ε I`. -/
  L0 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `M − ε I`. -/
  D0 : Array RatLit
  /-- Factor of `K − λ M`. -/
  L : Array (Array RatLit)
  /-- Diagonal of the factorisation of `K − λ M`. -/
  D : Array RatLit
  /-- Optional trial vector for the upper bound `R(φ)`. -/
  trialVector : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified natural-frequency certificate. -/
structure VerifiedFrequency where
  /-- Number of degrees of freedom. -/
  n : ℕ
  /-- The (undamped) system. -/
  sys : LinearVibration (Fin n) ℚ
  /-- The certificate. -/
  cert : LinearVibration.FreqCert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid sys
  /-- Upper end `R(φ)` of the bracket, when a trial vector was given. -/
  upper : Option ℚ
  /-- **Proof** that the upper end is a Rayleigh quotient. -/
  upper_spec : ∀ μ, upper = some μ →
    ∃ φ, 0 < quadForm sys.M φ ∧ LinearVibration.rayleigh sys φ = μ

/-- With a trial vector, every Rayleigh lower bound is at most the certified
upper end `μ`; in particular `λ ≤ μ`. -/
theorem VerifiedFrequency.bound_le_upper (V : VerifiedFrequency) {μ : ℚ} (hμ : V.upper = some μ)
    {l : ℚ} (hl : LinearVibration.IsRayleighBound V.sys l) : l ≤ μ := by
  obtain ⟨φ, hφ, rfl⟩ := V.upper_spec μ hμ
  exact LinearVibration.rayleighBound_le hl hφ

/-- Every real mode `K φ = μ M φ`, `φ ≠ 0`, has `μ = ω² ≥ λ`. -/
theorem VerifiedFrequency.le_of_mode (V : VerifiedFrequency) {φ : Fin V.n → ℝ} (hφ : φ ≠ 0)
    {μ : ℝ} (hmode : V.sys.K.map (Rat.cast : ℚ → ℝ) *ᵥ φ =
      μ • (V.sys.M.map (Rat.cast : ℚ → ℝ) *ᵥ φ)) :
    (V.cert.lam : ℝ) ≤ μ :=
  V.valid.map_rat.le_of_mode hφ hmode

section Parse

/-- Validate a raw natural-frequency certificate. -/
def verifyFrequency (c : FrequencyLit) : Except String VerifiedFrequency := do
  unless c.kind = "vibration-frequency" do
    throw s!"kind: expected \"vibration-frequency\", got \"{c.kind}\""
  let n := c.M.size
  checkMatrix "M" c.M n n
  checkMatrix "K" c.K n n
  checkMatrix "L0" c.L0 n n
  checkMatrix "L" c.L n n
  checkVector "D0" c.D0 n
  checkVector "D" c.D n
  if c.«lambda».den = 0 then throw "lambda: zero denominator"
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  let sys : LinearVibration (Fin n) ℚ := ⟨mat c.M, 0, mat c.K⟩
  let cert : LinearVibration.FreqCert (Fin n) ℚ :=
    ⟨c.«lambda».toRat, c.epsilon.toRat, mat c.L0, vec c.D0, mat c.L, vec c.D⟩
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₀ i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D i < 0)) then
    throw s!"D[{i}] is negative"
  unless decide (sys.M - cert.eps • 1 = cert.L₀ * diagonal cert.D₀ * cert.L₀ᵀ) do
    throw "M - epsilon·I ≠ L0·diag(D0)·L0ᵀ"
  unless decide (sys.K - cert.lam • sys.M = cert.L * diagonal cert.D * cert.Lᵀ) do
    throw "K - lambda·M ≠ L·diag(D)·Lᵀ"
  if h : cert.Valid sys then
    match c.trialVector with
    | none => pure ⟨n, sys, cert, h, none, fun _ h => by simp at h⟩
    | some tv =>
      checkVector "trialVector" tv n
      let φ := vec tv
      if hφ : 0 < quadForm sys.M φ then
        pure ⟨n, sys, cert, h, some (LinearVibration.rayleigh sys φ),
          fun μ hμ => ⟨φ, hφ, by simpa using hμ⟩⟩
      else throw "trialVector: φᵀ M φ must be > 0"
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyFrequency` it. -/
def verifyFrequencyJson (s : String) : Except String VerifiedFrequency := do
  let j ← Json.parse s
  let c ← fromJson? (α := FrequencyLit) j
  verifyFrequency c

end Parse

end EngFacts.Cert
