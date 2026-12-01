/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Schema
import EngFacts.Control.Lyapunov

/-!
# Lyapunov certificates for discrete-time linear systems (JSON)

A `dlti-lyapunov` certificate claims that `x_{k+1} = A x_k` is exponentially
stable, with the witness described in `EngFacts.Control.Lyapunov`:

```json
{ "kind": "dlti-lyapunov",
  "A": [[...]], "P": [[...]], "epsilon": {...}, "rho": {...},
  "L1": [[...]], "D1": [...], "L2": [[...]], "D2": [...] }
```

all `n × n` matrices / length-`n` vectors of exact rationals, with
`P − εI = L1·diag(D1)·L1ᵀ`, `ρP − AᵀPA = L2·diag(D2)·L2ᵀ`, `D1, D2 ≥ 0`,
`ε > 0`, `0 ≤ ρ < 1`.

On success, `verifyLyapunov` returns a `VerifiedLyapunov`, which carries a
proof of `LyapunovCert.Valid`; the decay, transient-bound and convergence
theorems then apply to the parsed `A`.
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

section Parse

private def checkVector (name : String) (a : Array RatLit) (len : Nat) : Except String Unit := do
  unless a.size = len do throw s!"{name}: expected {len} entries, got {a.size}"
  if a.any (·.den == 0) then throw s!"{name}: zero denominator"

private def vecEntry (a : Array RatLit) (i : Nat) : ℚ := (a.getD i default).toRat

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

end Parse

end EngFacts.Cert
