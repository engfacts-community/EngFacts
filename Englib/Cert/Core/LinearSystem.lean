/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.VerifiedSolve

/-!
# Linear system certificates (JSON)

A `linear-system` certificate gives a linear model `K u = f` (a finite element model, a circuit,
a heat network) and the answer `v` of a solver working in floating point. The checker proves how
far `v` can be from the exact solution, and that every entry stays within its limit.

```json
{ "kind": "linear-system", "K": [[]], "f": [], "v": [], "R": [[]], "limit": [] }
```

`R` (optional) is a matrix close to the inverse of `K`; without it the checker uses the inverse of
the diagonal of `K`, which is enough for diagonally dominant models. `limit` (optional) is the
largest value allowed for each `|uᵢ|` (for example the largest displacement).

The checker computes, with exact fractions, the residual `f − K v`, the largest row sum `q` of
`|1 − R K|` and the largest entry `ρ` of `|R (f − K v)|`. It needs `q < 1`.

## Main definitions

* `Cert.LinearSystemLit`, `Cert.VerifiedLinearSystem`, `Cert.verifyLinearSystemJson`.

## Main statements

* `Cert.VerifiedLinearSystem.exact`: **the exact solution exists, every entry is within
  `ρ / (1 − q)` of `v` and within its limit**.
* `Cert.VerifiedLinearSystem.near`: every solution of `K u = f` is within `ρ / (1 − q)` of `v`.

## Tags

certificate, JSON, linear system, finite elements, error bound, floating point
-/

open Lean Matrix

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LinearSystemLit where
  /-- Must be `"linear-system"`. -/
  kind : String
  /-- Matrix `K` (square). -/
  K : Array (Array RatLit)
  /-- Right-hand side `f`. -/
  f : Array RatLit
  /-- Answer `v` of the solver. -/
  v : Array RatLit
  /-- Matrix close to the inverse of `K` (optional). -/
  R : Option (Array (Array RatLit)) := none
  /-- Largest `|uᵢ|` allowed (optional). -/
  limit : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified linear system certificate. -/
structure VerifiedLinearSystem where
  /-- Number of unknowns. -/
  n : ℕ
  /-- Matrix. -/
  K : Matrix (Fin n) (Fin n) ℚ
  /-- Right-hand side. -/
  f : Fin n → ℚ
  /-- Answer of the solver. -/
  v : Fin n → ℚ
  /-- Approximate inverse. -/
  R : Matrix (Fin n) (Fin n) ℚ
  /-- Largest row sum of `|1 − R K|`. -/
  q : ℚ
  /-- Largest entry of `|R (f − K v)|`. -/
  ρ : ℚ
  /-- Limits. -/
  lim : Fin n → ℚ
  /-- **Proof** of the check. -/
  ok : VerifiedSolve.RowSumLe (1 - R * K) q ∧ q < 1 ∧ (∀ i, |(R *ᵥ (f - K *ᵥ v)) i| ≤ ρ) ∧
    ∀ i, |v i| + ρ / (1 - q) ≤ lim i

/-- Every solution of `K u = f` is within `ρ / (1 − q)` of `v`, entry by entry. -/
theorem VerifiedLinearSystem.near (V : VerifiedLinearSystem) {u : Fin V.n → ℚ}
    (hu : V.K *ᵥ u = V.f) (i : Fin V.n) : |u i - V.v i| ≤ V.ρ / (1 - V.q) :=
  VerifiedSolve.error_bound V.ok.1 V.ok.2.1 hu V.ok.2.2.1 i

/-- **The exact solution exists, every entry is within `ρ / (1 − q)` of `v`, and within its
limit.** -/
theorem VerifiedLinearSystem.exact (V : VerifiedLinearSystem) :
    ∃ u, V.K *ᵥ u = V.f ∧ ∀ i, |u i - V.v i| ≤ V.ρ / (1 - V.q) ∧ |u i| ≤ V.lim i := by
  obtain ⟨u, hu, hb⟩ := VerifiedSolve.exists_solution V.ok.1 V.ok.2.1 V.ok.2.2.1
  refine ⟨u, hu, fun i => ⟨hb i, ?_⟩⟩
  calc |u i| = |(u i - V.v i) + V.v i| := by rw [sub_add_cancel]
    _ ≤ |u i - V.v i| + |V.v i| := abs_add_le _ _
    _ ≤ V.ρ / (1 - V.q) + |V.v i| := add_le_add_left (hb i) _
    _ = |V.v i| + V.ρ / (1 - V.q) := add_comm _ _
    _ ≤ V.lim i := V.ok.2.2.2 i

/-- Largest of a list of rationals, or 0 (to choose `q` and `ρ`; their check is separate). -/
def listMax (l : List ℚ) : ℚ := l.foldl max 0

/-- Validate a raw `linear-system` certificate. -/
def verifyLinearSystem (c : LinearSystemLit) : Except String VerifiedLinearSystem := do
  unless c.kind = "linear-system" do throw s!"kind: expected \"linear-system\", got \"{c.kind}\""
  let n := c.f.size
  if n = 0 then throw "f: no unknown given"
  checkMatrix "K" c.K n n
  checkVector "f" c.f n
  checkVector "v" c.v n
  let K : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.K i j
  let f : Fin n → ℚ := fun i => vecEntry c.f i
  let v : Fin n → ℚ := fun i => vecEntry c.v i
  let R : Matrix (Fin n) (Fin n) ℚ ← match c.R with
    | some r => do
      checkMatrix "R" r n n
      pure (Matrix.of fun i j => entry r i j)
    | none => do
      for i in List.finRange n do
        if K i i = 0 then throw s!"K: diagonal entry {i.val + 1} is zero; send a matrix R"
      pure (Matrix.diagonal fun i => (K i i)⁻¹)
  let G := 1 - R * K
  let q := listMax ((List.finRange n).map fun i => ∑ j, |G i j|)
  let r := R *ᵥ (f - K *ᵥ v)
  let ρ := listMax ((List.finRange n).map fun i => |r i|)
  unless decide (q < 1) do
    throw s!"R is not close enough to the inverse of K: a row of |1 − R K| adds up to {
      showDecUp q 4}; it must be below 1. Send a better R"
  let lim : Fin n → ℚ ← match c.limit with
    | some l => do
      checkVector "limit" l n
      pure fun i => vecEntry l i
    | none => pure fun i => |v i| + ρ / (1 - q)
  if h : VerifiedSolve.RowSumLe G q ∧ q < 1 ∧ (∀ i, |r i| ≤ ρ) ∧
      ∀ i, |v i| + ρ / (1 - q) ≤ lim i then
    pure ⟨n, K, f, v, R, q, ρ, lim, h⟩
  else
    for i in List.finRange n do
      unless decide (|v i| + ρ / (1 - q) ≤ lim i) do
        throw s!"entry {i.val + 1}: |v| plus the error bound is {
          showDecUp (|v i| + ρ / (1 - q)) 6}; the limit is {showDec (lim i) 6}"
    throw "the check failed"

/-- Parse a JSON string and `verifyLinearSystem` it. -/
def verifyLinearSystemJson (s : String) : Except String VerifiedLinearSystem := do
  let j ← Json.parse s
  let c ← fromJson? (α := LinearSystemLit) j
  verifyLinearSystem c

end Englib.Cert
