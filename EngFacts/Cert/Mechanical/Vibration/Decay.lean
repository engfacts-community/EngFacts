/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Vibration.Decay

/-!
# Vibration-decay certificates (JSON)

A `vibration-decay` certificate claims that every free vibration of
`M ẍ + C ẋ + K x = 0` decays at least like `e^{−α t}`:

```json
{ "kind": "vibration-decay", "M": [[...]], "C": [[...]], "K": [[...]],
  "Minv": [[...]], "P": [[...]], "epsilon": {...}, "alpha": {...},
  "L1": [[...]], "D1": [...], "L2": [[...]], "D2": [...] }
```

`M`, `C`, `K`, `Minv` are `n × n`; the Lyapunov data `P`, `L1`, `L2` are
`2n × 2n` and `D1`, `D2` have `2n` entries, for the state `(x, ẋ)` in this
order (displacements first). The checker verifies `Minv · M = I` and the
continuous-time Lyapunov certificate (`StateSpace.CTLyapunovCert.Valid`) for
the first-order matrix `[[0, I], [−Minv K, −Minv C]]`.

## Main definitions

* `Cert.DecayLit`: the raw schema; `Cert.VerifiedDecay`.
* `Cert.verifyDecayJson`.

## Main statements

* `Cert.VerifiedDecay.sq_le`: for every real free vibration,
  `x i (t)² ≤ e^{−2αt} V(z(0)) / ε` for `t ≥ 0`.

## Tags

certificate, vibration, decay rate, damping, JSON
-/

open Lean Matrix

namespace EngFacts.Cert

/-- Raw (untrusted) vibration-decay certificate. -/
structure DecayLit where
  /-- Must be `"vibration-decay"`. -/
  kind : String
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Damping matrix. -/
  C : Array (Array RatLit)
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Inverse of the mass matrix (checked). -/
  Minv : Array (Array RatLit)
  /-- Lyapunov matrix for the state `(x, ẋ)` (`2n × 2n`). -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- Decay rate `α > 0`. -/
  alpha : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- Factor of `−(AᵀP + PA) − 2αP`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `−(AᵀP + PA) − 2αP`. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified vibration-decay certificate. -/
structure VerifiedDecay where
  /-- Number of degrees of freedom. -/
  n : ℕ
  /-- The system. -/
  sys : LinearVibration (Fin n) ℚ
  /-- Inverse of the mass matrix. -/
  Minv : Matrix (Fin n) (Fin n) ℚ
  /-- The Lyapunov certificate for the first-order system. -/
  cert : StateSpace.CTLyapunovCert (Fin n ⊕ Fin n) ℚ
  /-- **Proof** that `Minv · M = I`. -/
  hM : Minv * sys.M = 1
  /-- **Proof** of the Lyapunov certificate. -/
  valid : cert.Valid (LinearVibration.firstOrder Minv sys)

/-- The system over `ℝ`. -/
def VerifiedDecay.real (V : VerifiedDecay) : LinearVibration (Fin V.n) ℝ :=
  ⟨V.sys.M.map Rat.cast, V.sys.C.map Rat.cast, V.sys.K.map Rat.cast⟩

/-- **Decay of every free vibration**: `x i (t)² ≤ e^{−2αt} V(z(0)) / ε` for
`t ≥ 0`, with `V(z) = zᵀ P z` and the certified `α`, `ε`. -/
theorem VerifiedDecay.sq_le (V : VerifiedDecay) {x v : ℝ → Fin V.n → ℝ}
    (h : V.real.IsSolution x v) {t : ℝ} (ht : 0 ≤ t) (i : Fin V.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) *
      quadForm (V.cert.P.map Rat.cast) (LinearVibration.state x v 0) / (V.cert.eps : ℝ) := by
  have hM : V.Minv.map (Rat.cast : ℚ → ℝ) * V.real.M = 1 := by
    ext i j
    have e := congrArg (fun r : ℚ => (r : ℝ)) (congrFun (congrFun V.hM i) j)
    simp only [VerifiedDecay.real, Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply] at e ⊢
    push_cast [apply_ite] at e
    by_cases hij : i = j <;> simp_all
  have hc := V.valid.map_rat
  rw [LinearVibration.firstOrder_map] at hc
  exact LinearVibration.decay_sq_le hM hc h ht i

section Parse

/-- Validate a raw vibration-decay certificate. -/
def verifyDecay (c : DecayLit) : Except String VerifiedDecay := do
  unless c.kind = "vibration-decay" do
    throw s!"kind: expected \"vibration-decay\", got \"{c.kind}\""
  let n := c.M.size
  for (a, nm) in [(c.M, "M"), (c.C, "C"), (c.K, "K"), (c.Minv, "Minv")] do
    checkMatrix nm a n n
  for (a, nm) in [(c.P, "P"), (c.L1, "L1"), (c.L2, "L2")] do
    checkMatrix nm a (2 * n) (2 * n)
  checkVector "D1" c.D1 (2 * n)
  checkVector "D2" c.D2 (2 * n)
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let flat : Fin n ⊕ Fin n → Nat := Sum.elim (fun i => i.val) (fun i => n + i.val)
  let mat2 (a : Array (Array RatLit)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ :=
    fun p q => entry a (flat p) (flat q)
  let vec2 (a : Array RatLit) : Fin n ⊕ Fin n → ℚ := fun p => vecEntry a (flat p)
  let sys : LinearVibration (Fin n) ℚ := ⟨mat c.M, mat c.C, mat c.K⟩
  let Minv := mat c.Minv
  let cert : StateSpace.CTLyapunovCert (Fin n ⊕ Fin n) ℚ :=
    { P := mat2 c.P, eps := c.epsilon.toRat, alpha := c.alpha.toRat,
      L₁ := mat2 c.L1, D₁ := vec2 c.D1, L₂ := mat2 c.L2, D₂ := vec2 c.D2 }
  if hM : Minv * sys.M = 1 then
    let A := LinearVibration.firstOrder Minv sys
    unless decide (0 < cert.eps) do throw "epsilon must be > 0"
    unless decide (0 < cert.alpha) do throw "alpha must be > 0"
    unless decide (cert.P - cert.eps • 1 = cert.L₁ * diagonal cert.D₁ * cert.L₁ᵀ) do
      throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
    unless decide (-(Aᵀ * cert.P + cert.P * A) - (2 * cert.alpha) • cert.P =
        cert.L₂ * diagonal cert.D₂ * cert.L₂ᵀ) do
      throw "-(AᵀP + PA) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ for A = [[0, I], [-Minv K, -Minv C]]"
    if h : cert.Valid A then pure ⟨n, sys, Minv, cert, hM, h⟩
    else throw "certificate invalid (check the signs of D1, D2)"
  else throw "Minv · M ≠ I"

/-- Parse a JSON string and `verifyDecay` it. -/
def verifyDecayJson (s : String) : Except String VerifiedDecay := do
  let j ← Json.parse s
  let c ← fromJson? (α := DecayLit) j
  verifyDecay c

end Parse

end EngFacts.Cert
