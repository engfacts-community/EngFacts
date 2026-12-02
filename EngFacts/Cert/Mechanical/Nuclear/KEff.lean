/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.KEff

/-!
# Multiplication factor certificates (JSON)

A `k-eff-bounds` certificate gives the matrices of a discrete criticality
problem `F φ = k M φ`, an importance vector and a bracket of `k`:

```json
{ "kind": "k-eff-bounds", "loss": [[...]], "production": [[...]],
  "importance": [...], "lower": {...}, "upper": {...} }
```

## Main definitions

* `Cert.KEffLit`, `Cert.VerifiedKEff`, `Cert.verifyKEffJson`.

## Main statements

* `Cert.VerifiedKEff.mem_Icc`: every real non-negative mode has `k` in the bracket.

## Tags

certificate, k_eff, criticality, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- Raw (untrusted) multiplication factor certificate. -/
structure KEffLit where
  /-- Must be `"k-eff-bounds"`. -/
  kind : String
  /-- Loss matrix `M`. -/
  loss : Array (Array RatLit)
  /-- Fission production matrix `F`. -/
  production : Array (Array RatLit)
  /-- Importance vector `w`. -/
  importance : Array RatLit
  /-- Lower bound of `k`. -/
  lower : RatLit
  /-- Upper bound of `k`. -/
  upper : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified multiplication factor certificate. -/
structure VerifiedKEff where
  /-- Number of unknowns. -/
  n : ℕ
  /-- Loss matrix. -/
  M : Fin n → Fin n → ℚ
  /-- Production matrix. -/
  F : Fin n → Fin n → ℚ
  /-- Importance. -/
  w : Fin n → ℚ
  /-- Lower bound. -/
  lo : ℚ
  /-- Upper bound. -/
  hi : ℚ
  /-- **Proof** of the bracket. -/
  ok : ImportanceBound M F w lo hi

/-- Every real non-negative mode has its `k` in the bracket. -/
theorem VerifiedKEff.mem_Icc (V : VerifiedKEff) {k : ℝ} {φ : Fin V.n → ℝ}
    (h : IsMode (fun i j => (V.M i j : ℝ)) (fun i j => (V.F i j : ℝ)) k φ) :
    (V.lo : ℝ) ≤ k ∧ k ≤ V.hi :=
  h.mem_Icc_real V.ok

/-- Validate a raw multiplication factor certificate. -/
def verifyKEff (c : KEffLit) : Except String VerifiedKEff := do
  unless c.kind = "k-eff-bounds" do
    throw s!"kind: expected \"k-eff-bounds\", got \"{c.kind}\""
  let n := c.loss.size
  if n = 0 then throw "loss: empty matrix"
  checkMatrix "loss" c.loss n n
  checkMatrix "production" c.production n n
  checkVector "importance" c.importance n
  checkVector "lower" #[c.lower] 1
  checkVector "upper" #[c.upper] 1
  let M : Fin n → Fin n → ℚ := fun i j => entry c.loss i j
  let F : Fin n → Fin n → ℚ := fun i j => entry c.production i j
  let w : Fin n → ℚ := fun i => vecEntry c.importance i
  let lo := c.lower.toRat
  let hi := c.upper.toRat
  for j in List.finRange n do
    let m := weighted w M j
    let f := weighted w F j
    unless 0 < m do throw s!"unknown {j}: weighted loss {m} is not positive"
    unless lo * m ≤ f do throw s!"unknown {j}: lower bound {lo} not proved, ratio {f / m}"
    unless f ≤ hi * m do throw s!"unknown {j}: upper bound {hi} not proved, ratio {f / m}"
  if h : ImportanceBound M F w lo hi then pure ⟨n, M, F, w, lo, hi, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyKEff` it. -/
def verifyKEffJson (s : String) : Except String VerifiedKEff := do
  let j ← Json.parse s
  let c ← fromJson? (α := KEffLit) j
  verifyKEff c

end EngFacts.Cert
