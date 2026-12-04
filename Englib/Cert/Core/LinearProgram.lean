/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.LinearProgram

/-!
# Optimal plan certificates (JSON)

An `lp-optimal` certificate claims that a plan `x` is the cheapest, within `gap`, of all plans
with `A x ≥ b` and `x ≥ 0` (the cheapest mix, the cheapest dispatch, the cheapest cutting plan).
The solver also sends the prices `y` of the constraints (its dual solution).

```json
{ "kind": "lp-optimal", "A": [[]], "b": [], "c": [], "x": [], "y": [], "gap": {} }
```

The checker verifies that `x` meets the constraints, that `y ≥ 0` with `yᵀ A ≤ c`, and that
`c ⬝ x − b ⬝ y ≤ gap`. Constraints of the form `≤` are written as `≥` by changing signs, and an
equality as two inequalities.

## Main definitions

* `Cert.LPOptimalLit`, `Cert.VerifiedLPOptimal`, `Cert.verifyLPOptimalJson`.

## Main statements

* `Cert.VerifiedLPOptimal.near_optimal`: **no plan is cheaper than `x` by more than `gap`**.
* `Cert.VerifiedLPOptimal.lower`: every plan costs at least `b ⬝ y`.

## Tags

certificate, JSON, linear programming, optimisation, duality
-/

open Lean Matrix

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LPOptimalLit where
  /-- Must be `"lp-optimal"`. -/
  kind : String
  /-- Constraint matrix (constraints × variables). -/
  A : Array (Array RatLit)
  /-- Right-hand sides. -/
  b : Array RatLit
  /-- Costs. -/
  c : Array RatLit
  /-- Plan. -/
  x : Array RatLit
  /-- Prices (dual solution). -/
  y : Array RatLit
  /-- Largest gap claimed. -/
  gap : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified optimal plan certificate. -/
structure VerifiedLPOptimal where
  /-- Constraints. -/
  m : ℕ
  /-- Variables. -/
  n : ℕ
  /-- Matrix. -/
  A : Matrix (Fin m) (Fin n) ℚ
  /-- Right-hand sides. -/
  b : Fin m → ℚ
  /-- Costs. -/
  c : Fin n → ℚ
  /-- Plan. -/
  x : Fin n → ℚ
  /-- Prices. -/
  y : Fin m → ℚ
  /-- Gap. -/
  ε : ℚ
  /-- **Proof** of the check. -/
  ok : LinearProgram.Feasible A b x ∧ LinearProgram.DualFeasible A c y ∧ c ⬝ᵥ x - b ⬝ᵥ y ≤ ε

/-- **No plan is cheaper than `x` by more than the gap.** -/
theorem VerifiedLPOptimal.near_optimal (V : VerifiedLPOptimal) {x' : Fin V.n → ℚ}
    (h : LinearProgram.Feasible V.A V.b x') : V.c ⬝ᵥ V.x ≤ V.c ⬝ᵥ x' + V.ε :=
  LinearProgram.near_optimal V.ok.2.1 V.ok.2.2 h

/-- Every plan costs at least `b ⬝ y`. -/
theorem VerifiedLPOptimal.lower (V : VerifiedLPOptimal) {x' : Fin V.n → ℚ}
    (h : LinearProgram.Feasible V.A V.b x') : V.b ⬝ᵥ V.y ≤ V.c ⬝ᵥ x' :=
  LinearProgram.weak_duality h V.ok.2.1

/-- Validate a raw `lp-optimal` certificate. -/
def verifyLPOptimal (c : LPOptimalLit) : Except String VerifiedLPOptimal := do
  unless c.kind = "lp-optimal" do throw s!"kind: expected \"lp-optimal\", got \"{c.kind}\""
  let m := c.b.size
  let n := c.c.size
  if m = 0 ∨ n = 0 then throw "b, c: no constraint or no variable given"
  checkMatrix "A" c.A m n
  checkVector "b" c.b m
  checkVector "c" c.c n
  checkVector "x" c.x n
  checkVector "y" c.y m
  checkVector "gap" #[c.gap] 1
  let A : Matrix (Fin m) (Fin n) ℚ := Matrix.of fun i j => entry c.A i j
  let b : Fin m → ℚ := fun i => vecEntry c.b i
  let cost : Fin n → ℚ := fun j => vecEntry c.c j
  let x : Fin n → ℚ := fun j => vecEntry c.x j
  let y : Fin m → ℚ := fun i => vecEntry c.y i
  let ε := c.gap.toRat
  if h : LinearProgram.Feasible A b x ∧ LinearProgram.DualFeasible A cost y ∧
      cost ⬝ᵥ x - b ⬝ᵥ y ≤ ε then
    pure ⟨m, n, A, b, cost, x, y, ε, h⟩
  else
    for j in List.finRange n do
      unless decide (0 ≤ x j) do throw s!"x: variable {j.val + 1} is negative"
    for i in List.finRange m do
      unless decide (b i ≤ (A *ᵥ x) i) do
        throw s!"constraint {i.val + 1} is not met: {showDec ((A *ᵥ x) i) 6} < {showDec (b i) 6}"
      unless decide (0 ≤ y i) do throw s!"y: price {i.val + 1} is negative"
    for j in List.finRange n do
      unless decide ((y ᵥ* A) j ≤ cost j) do
        throw s!"y: the prices give variable {j.val + 1} the value {showDec ((y ᵥ* A) j) 6
          }, above its cost {showDec (cost j) 6}"
    throw s!"the gap is {showDecUp (cost ⬝ᵥ x - b ⬝ᵥ y) 6}; at most {showDec ε 6} was claimed"

/-- Parse a JSON string and `verifyLPOptimal` it. -/
def verifyLPOptimalJson (s : String) : Except String VerifiedLPOptimal := do
  let j ← Json.parse s
  let c ← fromJson? (α := LPOptimalLit) j
  verifyLPOptimal c

end Englib.Cert
