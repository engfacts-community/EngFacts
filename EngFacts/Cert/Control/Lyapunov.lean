/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Control.Lyapunov.Continuous
import EngFacts.Control.Lyapunov.Discrete

/-!
# Lyapunov certificates for linear systems (JSON)

A `dlti-lyapunov` certificate claims that `x_{k+1} = A x_k` is exponentially
stable, with the witness of `EngFacts.Control.Lyapunov.Discrete`:

```json
{ "kind": "dlti-lyapunov",
  "A": [[...]], "P": [[...]], "epsilon": {...}, "rho": {...},
  "L1": [[...]], "D1": [...], "L2": [[...]], "D2": [...] }
```

all `n × n` matrices or length-`n` vectors of exact rationals, with
`P − εI = L1·diag(D1)·L1ᵀ`, `ρP − AᵀPA = L2·diag(D2)·L2ᵀ`, `D1, D2 ≥ 0`,
`ε > 0`, `0 ≤ ρ < 1`.

A `ctlti-lyapunov` certificate claims that `ẋ = A x` is exponentially
stable, with the witness of `EngFacts.Control.Lyapunov.Continuous`: the same
fields with `alpha` (`α > 0`) instead of `rho`, and
`−(AᵀP + PA) − 2αP = L2·diag(D2)·L2ᵀ`.

## Main definitions

* `Cert.LyapunovLit`, `Cert.CTLyapunovLit`: the raw, untrusted schemas.
* `Cert.VerifiedLyapunov`: the parsed `A` and certificate, with a **proof**
  of `LyapunovCert.Valid`.
* `Cert.verifyLyapunov`, `Cert.verifyLyapunovJson`.
* `Cert.VerifiedCTLyapunov`, `Cert.verifyCTLyapunov`,
  `Cert.verifyCTLyapunovJson`.

## Main statements

* `Cert.VerifiedLyapunov.sq_le`, `Cert.VerifiedLyapunov.tendsto_zero`: the
  transient bound and convergence for every verified certificate.
* `Cert.VerifiedCTLyapunov.sq_le`, `Cert.VerifiedCTLyapunov.tendsto_zero`:
  the same for every real solution of `ẋ = A x`, with `A` the certified
  rational matrix.

## Tags

certificate, Lyapunov function, exponential stability, discrete time,
continuous time, JSON
-/

open Lean Matrix EngFacts.StateSpace

namespace EngFacts.Cert

/-- Raw (untrusted) Lyapunov certificate. -/
structure LyapunovLit where
  /-- Must be `"dlti-lyapunov"`. -/
  kind : String
  /-- System matrix of `x_{k+1} = A x_k`. -/
  A : Array (Array RatLit)
  /-- Lyapunov matrix. -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- `0 ≤ ρ < 1`. -/
  rho : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- Factor of `ρ P − Aᵀ P A`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `ρ P − Aᵀ P A`. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified Lyapunov certificate: system, witness, and a validity proof. -/
structure VerifiedLyapunov where
  /-- State dimension. -/
  n : ℕ
  /-- System matrix. -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- The witness. -/
  cert : LyapunovCert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid A

/-- Every verified certificate gives the transient bound
`(Aᵏ x)ᵢ² ≤ ρᵏ V(x) / ε`. -/
theorem VerifiedLyapunov.sq_le (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (k : ℕ) (i : Fin V.n) :
    ((V.A ^ k) *ᵥ x) i ^ 2 ≤ V.cert.rho ^ k * quadForm V.cert.P x / V.cert.eps :=
  V.valid.sq_le x k i

/-- Every verified certificate gives convergence to `0`. -/
theorem VerifiedLyapunov.tendsto_zero (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (i : Fin V.n) :
    Filter.Tendsto (fun k => ((V.A ^ k) *ᵥ x) i) Filter.atTop (nhds 0) :=
  V.valid.tendsto_zero x i

/-- Raw (untrusted) continuous-time Lyapunov certificate. -/
structure CTLyapunovLit where
  /-- Must be `"ctlti-lyapunov"`. -/
  kind : String
  /-- System matrix of `ẋ = A x`. -/
  A : Array (Array RatLit)
  /-- Lyapunov matrix. -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- Decay rate `α > 0`. -/
  alpha : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- Factor of `−(Aᵀ P + P A) − 2α P`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `−(Aᵀ P + P A) − 2α P`. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified continuous-time certificate: system, witness, validity proof. -/
structure VerifiedCTLyapunov where
  /-- State dimension. -/
  n : ℕ
  /-- System matrix (exact rationals). -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- The witness. -/
  cert : CTLyapunovCert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid A

/-- The certificate over `ℝ`, where solutions of `ẋ = A x` live. -/
def VerifiedCTLyapunov.real (V : VerifiedCTLyapunov) : CTLyapunovCert (Fin V.n) ℝ :=
  ⟨V.cert.P.map Rat.cast, V.cert.eps, V.cert.alpha, V.cert.L₁.map Rat.cast,
    fun i => (V.cert.D₁ i : ℝ), V.cert.L₂.map Rat.cast, fun i => (V.cert.D₂ i : ℝ)⟩

/-- Every real solution of `ẋ = A x` obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem VerifiedCTLyapunov.sq_le (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (V.A.map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin V.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) * quadForm V.real.P (x 0) /
      (V.cert.eps : ℝ) :=
  V.valid.map_rat.sq_le hx ht i

/-- Every real solution of `ẋ = A x` tends to `0`. -/
theorem VerifiedCTLyapunov.tendsto_zero (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (V.A.map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) (i : Fin V.n) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  V.valid.map_rat.tendsto_zero hx i

section Parse

/-- Validate a raw Lyapunov certificate. -/
def verifyLyapunov (c : LyapunovLit) : Except String VerifiedLyapunov := do
  unless c.kind = "dlti-lyapunov" do throw s!"kind: expected \"dlti-lyapunov\", got \"{c.kind}\""
  let n := c.A.size
  checkMatrix "A" c.A n n
  checkMatrix "P" c.P n n
  checkMatrix "L1" c.L1 n n
  checkMatrix "L2" c.L2 n n
  checkVector "D1" c.D1 n
  checkVector "D2" c.D2 n
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.rho.den = 0 then throw "rho: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  let A := mat c.A
  let cert : LyapunovCert (Fin n) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, rho := c.rho.toRat,
      L₁ := mat c.L1, D₁ := vec c.D1, L₂ := mat c.L2, D₂ := vec c.D2 }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.rho ∧ cert.rho < 1) do throw "rho must satisfy 0 ≤ rho < 1"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₂ i < 0)) then
    throw s!"D2[{i}] is negative"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * Matrix.diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  unless decide (cert.rho • cert.P - Aᵀ * cert.P * A =
      cert.L₂ * Matrix.diagonal cert.D₂ * cert.L₂ᵀ) do
    throw "rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ"
  if h : cert.Valid A then pure ⟨n, A, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyLyapunov` it. -/
def verifyLyapunovJson (s : String) : Except String VerifiedLyapunov := do
  let j ← Json.parse s
  let c ← fromJson? (α := LyapunovLit) j
  verifyLyapunov c

/-- Validate a raw continuous-time Lyapunov certificate. -/
def verifyCTLyapunov (c : CTLyapunovLit) : Except String VerifiedCTLyapunov := do
  unless c.kind = "ctlti-lyapunov" do
    throw s!"kind: expected \"ctlti-lyapunov\", got \"{c.kind}\""
  let n := c.A.size
  checkMatrix "A" c.A n n
  checkMatrix "P" c.P n n
  checkMatrix "L1" c.L1 n n
  checkMatrix "L2" c.L2 n n
  checkVector "D1" c.D1 n
  checkVector "D2" c.D2 n
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  let A := mat c.A
  let cert : CTLyapunovCert (Fin n) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, alpha := c.alpha.toRat,
      L₁ := mat c.L1, D₁ := vec c.D1, L₂ := mat c.L2, D₂ := vec c.D2 }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 < cert.alpha) do throw "alpha must be > 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₂ i < 0)) then
    throw s!"D2[{i}] is negative"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * Matrix.diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  unless decide (-(Aᵀ * cert.P + cert.P * A) - (2 * cert.alpha) • cert.P =
      cert.L₂ * Matrix.diagonal cert.D₂ * cert.L₂ᵀ) do
    throw "-(Aᵀ·P + P·A) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ"
  if h : cert.Valid A then pure ⟨n, A, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyCTLyapunov` it. -/
def verifyCTLyapunovJson (s : String) : Except String VerifiedCTLyapunov := do
  let j ← Json.parse s
  let c ← fromJson? (α := CTLyapunovLit) j
  verifyCTLyapunov c

end Parse

end EngFacts.Cert
