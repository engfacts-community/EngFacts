/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.Stability

/-!
# Buckling certificates (JSON)

A `buckling` certificate claims that a structure is stable for every load factor from `0` up to
`factor`. `K` is the stiffness matrix and `KG` the geometric stiffness of the reference load (the
load softens the structure by `μ KG` at the load factor `μ`).

```json
{ "kind": "buckling", "K": [[]], "KG": [[]], "factor": {}, "trial": [], "required": {} }
```

The checker factorises `K` and `K − factor · KG` as `L D Lᵀ` with exact fractions and checks that
every `D` is positive. An optional `trial` shape gives an upper bound: the structure is not stable
at its Rayleigh quotient `xᵀ K x / xᵀ KG x` or above. An optional `required` factor must be at most
`factor`.

## Main definitions

* `Cert.BucklingLit`, `Cert.VerifiedBuckling`, `Cert.verifyBucklingJson`, `Cert.ldlCompute`.

## Main statements

* `Cert.VerifiedBuckling.stable`: **stable at every load factor from `0` to `factor`**.
* `Cert.VerifiedBuckling.unstable`: **not stable at the Rayleigh quotient of the trial shape or
  above**.
* `Cert.VerifiedBuckling.required_stable`: stable at the required factor.

## Tags

certificate, JSON, buckling, stability, geometric stiffness, LDL
-/

open Lean Matrix

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BucklingLit where
  /-- Must be `"buckling"`. -/
  kind : String
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Geometric stiffness of the reference load. -/
  KG : Array (Array RatLit)
  /-- Load factor claimed stable. -/
  factor : RatLit
  /-- Trial buckling shape (optional). -/
  trial : Option (Array RatLit) := none
  /-- Required load factor (optional). -/
  required : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- `LDLᵀ` factorisation without pivoting, with exact fractions (untrusted: its result is checked
by `Stability.LDLCert`). -/
def ldlCompute (n : ℕ) (A : ℕ → ℕ → ℚ) : Array (Array ℚ) × Array ℚ := Id.run do
  let mut L : Array (Array ℚ) := Array.replicate n (Array.replicate n 0)
  let mut D : Array ℚ := Array.replicate n 0
  for j in [0:n] do
    let lj := L.getD j #[]
    let d := A j j - ((List.range j).map fun k => lj.getD k 0 ^ 2 * D.getD k 0).sum
    D := D.set! j d
    L := L.modify j fun row => row.set! j 1
    for i in [j + 1:n] do
      let li := L.getD i #[]
      let lj := L.getD j #[]
      let s := ((List.range j).map fun k => li.getD k 0 * lj.getD k 0 * D.getD k 0).sum
      let v := if d = 0 then 0 else (A i j - s) / d
      L := L.modify i fun row => row.set! j v
  return (L, D)

/-- A verified buckling certificate. -/
structure VerifiedBuckling where
  /-- Size. -/
  n : ℕ
  /-- Stiffness. -/
  K : Matrix (Fin n) (Fin n) ℚ
  /-- Geometric stiffness. -/
  B : Matrix (Fin n) (Fin n) ℚ
  /-- Certified load factor. -/
  factor : ℚ
  /-- Factors of `K`. -/
  L0 : Matrix (Fin n) (Fin n) ℚ
  /-- Pivots of `K`. -/
  D0 : Fin n → ℚ
  /-- Factors of `K − factor · B`. -/
  L1 : Matrix (Fin n) (Fin n) ℚ
  /-- Pivots of `K − factor · B`. -/
  D1 : Fin n → ℚ
  /-- Trial shape (zero when none). -/
  x : Fin n → ℚ
  /-- A trial shape was given. -/
  hasTrial : Bool
  /-- Required factor (`0` when none). -/
  required : ℚ
  /-- **Proof** of the check. -/
  ok : Stability.LDLCert K L0 D0 ∧ Stability.LDLCert (K - factor • B) L1 D1 ∧ 0 ≤ factor ∧
    (hasTrial = true → 0 < quadForm B x) ∧ 0 ≤ required ∧ required ≤ factor

/-- **Stable at every load factor from `0` to `factor`.** -/
theorem VerifiedBuckling.stable (V : VerifiedBuckling) {μ : ℚ} (h0 : 0 ≤ μ) (h1 : μ ≤ V.factor) :
    Stability.StableAt V.K V.B μ :=
  Stability.stable_between V.ok.1.posDef V.ok.2.1.posDef h0 h1

/-- Stable at the required factor. -/
theorem VerifiedBuckling.required_stable (V : VerifiedBuckling) :
    Stability.StableAt V.K V.B V.required :=
  V.stable V.ok.2.2.2.2.1 V.ok.2.2.2.2.2

/-- **Not stable at the Rayleigh quotient of the trial shape or above.** -/
theorem VerifiedBuckling.unstable (V : VerifiedBuckling) (h : V.hasTrial = true) {μ : ℚ}
    (hμ : quadForm V.K V.x / quadForm V.B V.x ≤ μ) : ¬ Stability.StableAt V.K V.B μ :=
  Stability.not_stable_of_rayleigh (V.ok.2.2.2.1 h) hμ

/-- Validate a raw `buckling` certificate. -/
def verifyBuckling (c : BucklingLit) : Except String VerifiedBuckling := do
  unless c.kind = "buckling" do throw s!"kind: expected \"buckling\", got \"{c.kind}\""
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  checkMatrix "K" c.K n n
  checkMatrix "KG" c.KG n n
  checkVector "factor" #[c.factor] 1
  let lam := c.factor.toRat
  let K : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.K i j
  let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.KG i j
  let mat (L : Array (Array ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => (L.getD i #[]).getD j 0
  let (l0, d0) := ldlCompute n fun i j => entry c.K i j
  let (l1, d1) := ldlCompute n fun i j => entry c.K i j - lam * entry c.KG i j
  let L0 := mat l0
  let L1 := mat l1
  let D0 : Fin n → ℚ := fun i => d0.getD i 0
  let D1 : Fin n → ℚ := fun i => d1.getD i 0
  for (d, what) in [(d0, "K"), (d1, s!"K − {showDec lam 4} KG")] do
    for j in [0:n] do
      unless decide (0 < d.getD j 0) do
        throw s!"{what} is not positive definite (pivot {j + 1} is {showDec (d.getD j 0) 6}): {
          ""}the structure is not shown stable; try a smaller factor"
  let (x, hasTrial) ← match c.trial with
    | some t => do
      checkVector "trial" t n
      pure ((fun i : Fin n => vecEntry t i), true)
    | none => pure ((fun _ : Fin n => (0 : ℚ)), false)
  let required ← match c.required with
    | some r => do
      checkVector "required" #[r] 1
      pure r.toRat
    | none => pure 0
  if h : Stability.LDLCert K L0 D0 ∧ Stability.LDLCert (K - lam • B) L1 D1 ∧ 0 ≤ lam ∧
      (hasTrial = true → 0 < quadForm B x) ∧ 0 ≤ required ∧ required ≤ lam then
    pure ⟨n, K, B, lam, L0, D0, L1, D1, x, hasTrial, required, h⟩
  else
    unless decide (0 ≤ lam) do throw "factor: must not be negative"
    if hasTrial ∧ ¬ decide (0 < quadForm B x) then
      throw "trial: the load does no work on this shape (xᵀ KG x ≤ 0); choose another shape"
    unless decide (0 ≤ required ∧ required ≤ lam) do
      throw s!"required factor {showDec required 4} is above the certified {showDec lam 4}"
    throw "K or KG is not symmetric (the factorisation does not give back the matrix)"

/-- Parse a JSON string and `verifyBuckling` it. -/
def verifyBucklingJson (s : String) : Except String VerifiedBuckling := do
  let j ← Json.parse s
  let c ← fromJson? (α := BucklingLit) j
  verifyBuckling c

end Englib.Cert
