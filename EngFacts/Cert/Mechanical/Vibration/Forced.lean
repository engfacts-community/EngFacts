/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Vibration.Forced

/-!
# Forced-vibration certificates (JSON)

A `forced-vibration` certificate claims the steady-state response of
`M ẍ + C ẋ + K x = F cos(Ω t)` and a bound on every displacement amplitude:

```json
{ "kind": "forced-vibration", "M": [[...]], "C": [[...]], "K": [[...]],
  "F": [...], "omega": {...}, "a": [...], "b": [...], "amplitudeLimits": [...] }
```

with `x(t) = a cos(Ω t) + b sin(Ω t)`; all exact rationals.

## Main definitions

* `Cert.ForcedLit`: the raw schema.
* `Cert.VerifiedForced`: parsed system and certificate with a **proof** of
  `LinearVibration.HarmonicCert.Valid`.
* `Cert.verifyForcedJson`.

## Main statements

* `Cert.VerifiedForced.isForcedSolution`, `Cert.VerifiedForced.abs_le`: the
  steady-state response solves the equation of motion over `ℝ`, and
  `|x i (t)| ≤ A i` for all `t`.

## Tags

certificate, forced vibration, steady state, amplitude, JSON
-/

open Lean Matrix

namespace EngFacts.Cert

/-- Raw (untrusted) forced-vibration certificate. -/
structure ForcedLit where
  /-- Must be `"forced-vibration"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Damping matrix. -/
  C : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Load amplitude vector. -/
  F : Array RatLit
  /-- Excitation circular frequency `Ω`. -/
  omega : RatLit
  /-- Cosine amplitudes. -/
  a : Array RatLit
  /-- Sine amplitudes. -/
  b : Array RatLit
  /-- Required bound on each displacement amplitude. -/
  amplitudeLimits : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified forced-vibration certificate. -/
structure VerifiedForced where
  /-- Number of degrees of freedom. -/
  n : ℕ
  /-- The system. -/
  sys : LinearVibration (Fin n) ℚ
  /-- The certificate. -/
  cert : LinearVibration.HarmonicCert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid sys

/-- The response of a verified certificate solves the forced equation of
motion (with the rational data cast to `ℝ`). -/
theorem VerifiedForced.isForcedSolution (V : VerifiedForced) :
    LinearVibration.IsForcedSolution
      ⟨V.sys.M.map (Rat.cast : ℚ → ℝ), V.sys.C.map Rat.cast, V.sys.K.map Rat.cast⟩
      (fun i => (V.cert.F i : ℝ)) V.cert.Ω
      (LinearVibration.harmonic (fun i => (V.cert.a i : ℝ)) (fun i => (V.cert.b i : ℝ)) V.cert.Ω)
      (LinearVibration.harmonicVel (fun i => (V.cert.a i : ℝ)) (fun i => (V.cert.b i : ℝ))
        V.cert.Ω) :=
  V.valid.map_rat.isForcedSolution

/-- Every displacement component stays within its limit at all times. -/
theorem VerifiedForced.abs_le (V : VerifiedForced) (t : ℝ) (i : Fin V.n) :
    |LinearVibration.harmonic (fun i => (V.cert.a i : ℝ)) (fun i => (V.cert.b i : ℝ))
      V.cert.Ω t i| ≤ V.cert.A i :=
  V.valid.map_rat.abs_le t i

section Parse

/-- Validate a raw forced-vibration certificate. -/
def verifyForced (c : ForcedLit) : Except String VerifiedForced := do
  unless c.kind = "forced-vibration" do
    throw s!"kind: expected \"forced-vibration\", got \"{c.kind}\""
  let n := c.M.size
  checkMatrix "M" c.M n n
  checkMatrix "C" c.C n n
  checkMatrix "K" c.K n n
  checkVector "F" c.F n
  checkVector "a" c.a n
  checkVector "b" c.b n
  checkVector "amplitudeLimits" c.amplitudeLimits n
  if c.omega.den = 0 then throw "omega: zero denominator"
  let mat (x : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry x i j
  let vec (x : Array RatLit) : Fin n → ℚ := fun i => vecEntry x i
  let sys : LinearVibration (Fin n) ℚ := ⟨mat c.M, mat c.C, mat c.K⟩
  let cert : LinearVibration.HarmonicCert (Fin n) ℚ :=
    ⟨vec c.F, c.omega.toRat, vec c.a, vec c.b, vec c.amplitudeLimits⟩
  unless decide ((sys.K - cert.Ω ^ 2 • sys.M) *ᵥ cert.a + cert.Ω • (sys.C *ᵥ cert.b) = cert.F) do
    throw "(K - Ω²M)·a + Ω·C·b ≠ F: a, b are not the steady-state response"
  unless decide ((sys.K - cert.Ω ^ 2 • sys.M) *ᵥ cert.b - cert.Ω • (sys.C *ᵥ cert.a) = 0) do
    throw "(K - Ω²M)·b - Ω·C·a ≠ 0: a, b are not the steady-state response"
  if let some i := (List.finRange n).find? fun i =>
      ¬ (0 ≤ cert.A i ∧ cert.a i ^ 2 + cert.b i ^ 2 ≤ cert.A i ^ 2) then
    throw s!"degree of freedom {i}: amplitude exceeds amplitudeLimits[{i}]"
  if h : cert.Valid sys then pure ⟨n, sys, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyForced` it. -/
def verifyForcedJson (s : String) : Except String VerifiedForced := do
  let j ← Json.parse s
  let c ← fromJson? (α := ForcedLit) j
  verifyForced c

end Parse

end EngFacts.Cert
