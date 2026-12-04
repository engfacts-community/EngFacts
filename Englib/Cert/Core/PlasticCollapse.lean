/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.LimitAnalysis

/-!
# Plastic collapse certificates (JSON)

A `plastic-collapse` certificate claims that a ductile structure carries a load pattern `p` times a
required factor (for example 1.5), and brackets its collapse load factor. It gives:

* the equilibrium matrix `A` (one row per degree of freedom, one column per member), the member
  capacities `capacity` (the same in tension and compression) and the load pattern `p`;
* a static solution: member forces `s` in equilibrium with `factor × p`, each within capacity;
* a collapse mechanism: nodal velocities `v` with `p ⬝ v > 0`.

```json
{ "kind": "plastic-collapse", "A": [[]], "capacity": [], "p": [], "factor": {}, "s": [],
  "v": [], "required": {} }
```

The collapse factor lies between `factor` and the factor of the mechanism. Rigid, perfectly
plastic members; buckling and fracture must be checked separately.

## Main definitions

* `Cert.PlasticCollapseLit`, `Cert.VerifiedPlasticCollapse`, `Cert.verifyPlasticCollapseJson`.

## Main statements

* `Cert.VerifiedPlasticCollapse.carries`: **the required load factor is carried** (static).
* `Cert.VerifiedPlasticCollapse.bracket`: **no static load factor exceeds the factor of the
  mechanism**.

## Tags

certificate, JSON, plastic collapse, limit analysis, load factor
-/

open Lean Matrix

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PlasticCollapseLit where
  /-- Must be `"plastic-collapse"`. -/
  kind : String
  /-- Equilibrium matrix (degrees of freedom × members). -/
  A : Array (Array RatLit)
  /-- Capacity of each member. -/
  capacity : Array RatLit
  /-- Load pattern. -/
  p : Array RatLit
  /-- Static load factor. -/
  factor : RatLit
  /-- Member forces of the static solution. -/
  s : Array RatLit
  /-- Velocities of the mechanism. -/
  v : Array RatLit
  /-- Load factor required. -/
  required : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified plastic collapse certificate. -/
structure VerifiedPlasticCollapse where
  /-- Degrees of freedom. -/
  d : ℕ
  /-- Members. -/
  m : ℕ
  /-- Equilibrium matrix. -/
  A : Matrix (Fin d) (Fin m) ℚ
  /-- Capacities. -/
  c : Fin m → ℚ
  /-- Load pattern. -/
  p : Fin d → ℚ
  /-- Static factor. -/
  μ : ℚ
  /-- Member forces. -/
  s : Fin m → ℚ
  /-- Mechanism. -/
  v : Fin d → ℚ
  /-- Required factor. -/
  req : ℚ
  /-- **Proof** of the check. -/
  ok : LimitAnalysis.Static A c p μ s ∧ (∀ k, 0 ≤ c k) ∧ 0 ≤ req ∧ req ≤ μ ∧ 0 < p ⬝ᵥ v

/-- The factor of the mechanism (an upper bound of the collapse factor). -/
def VerifiedPlasticCollapse.upper (V : VerifiedPlasticCollapse) : ℚ :=
  LimitAnalysis.dissipation V.A V.c V.v / (V.p ⬝ᵥ V.v)

/-- **The required load factor is carried**: forces within capacity balance `req × p`. -/
theorem VerifiedPlasticCollapse.carries (V : VerifiedPlasticCollapse) :
    ∃ s', LimitAnalysis.Static V.A V.c V.p V.req s' := by
  obtain ⟨hs, hc, h0, hle, -⟩ := V.ok
  rcases h0.lt_or_eq with hpos | hzero
  · have hμ : 0 < V.μ := hpos.trans_le hle
    have key := hs.scale hc (t := V.req / V.μ) (div_nonneg h0 hμ.le)
      ((div_le_one hμ).2 hle)
    rw [div_mul_cancel₀ _ hμ.ne'] at key
    exact ⟨_, key⟩
  · have key := hs.scale hc (t := 0) le_rfl zero_le_one
    rw [zero_mul, hzero] at key
    exact ⟨_, key⟩

/-- **No static load factor exceeds the factor of the mechanism.** -/
theorem VerifiedPlasticCollapse.bracket (V : VerifiedPlasticCollapse) {μ' : ℚ} {s' : Fin V.m → ℚ}
    (h : LimitAnalysis.Static V.A V.c V.p μ' s') : μ' ≤ V.upper :=
  LimitAnalysis.le_kinematic h V.ok.2.2.2.2

/-- Validate a raw `plastic-collapse` certificate. -/
def verifyPlasticCollapse (c : PlasticCollapseLit) : Except String VerifiedPlasticCollapse := do
  unless c.kind = "plastic-collapse" do
    throw s!"kind: expected \"plastic-collapse\", got \"{c.kind}\""
  let d := c.p.size
  let m := c.capacity.size
  if d = 0 ∨ m = 0 then throw "p, capacity: no degree of freedom or no member given"
  checkMatrix "A" c.A d m
  checkVector "capacity" c.capacity m
  checkVector "p" c.p d
  checkVector "s" c.s m
  checkVector "v" c.v d
  checkVector "data" #[c.factor, c.required] 2
  let A : Matrix (Fin d) (Fin m) ℚ := Matrix.of fun i k => entry c.A i k
  let cap : Fin m → ℚ := fun k => vecEntry c.capacity k
  let p : Fin d → ℚ := fun i => vecEntry c.p i
  let s : Fin m → ℚ := fun k => vecEntry c.s k
  let v : Fin d → ℚ := fun i => vecEntry c.v i
  let μ := c.factor.toRat
  let req := c.required.toRat
  if h : LimitAnalysis.Static A cap p μ s ∧ (∀ k, 0 ≤ cap k) ∧ 0 ≤ req ∧ req ≤ μ ∧
      0 < p ⬝ᵥ v then
    pure ⟨d, m, A, cap, p, μ, s, v, req, h⟩
  else
    for k in List.finRange m do
      unless decide (0 ≤ cap k) do throw s!"member {k.val + 1}: capacity must not be negative"
      unless decide (|s k| ≤ cap k) do
        throw s!"member {k.val + 1}: force {showDec (s k) 3} is beyond its capacity {
          showDec (cap k) 3}"
    for i in List.finRange d do
      unless decide ((A *ᵥ s) i = μ * p i) do
        throw s!"degree of freedom {i.val + 1}: the member forces give {showDec ((A *ᵥ s) i) 6
          }, the load is {showDec (μ * p i) 6}: not in equilibrium"
    unless decide (0 < p ⬝ᵥ v) do throw "v: the load must do positive work on the mechanism"
    unless decide (0 ≤ req) do throw "required: must not be negative"
    throw s!"the static factor {showDec μ 4} is below the required {showDec req 4}"

/-- Parse a JSON string and `verifyPlasticCollapse` it. -/
def verifyPlasticCollapseJson (s : String) : Except String VerifiedPlasticCollapse := do
  let j ← Json.parse s
  let c ← fromJson? (α := PlasticCollapseLit) j
  verifyPlasticCollapse c

end Englib.Cert
