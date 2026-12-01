/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Statics.Wrench

/-!
# Static-equilibrium certificates (JSON)

A `static-equilibrium` certificate claims that the applied loads and the
support reactions of a structure (for example, one load combination of a 3D
frame analysis) balance, within tolerances:

```json
{ "kind": "static-equilibrium",
  "applied":   [{"point": [x, y, z], "force": [Fx, Fy, Fz], "moment": [Mx, My, Mz]}, ...],
  "reactions": [{"point": [...], "force": [...], "moment": [...]}, ...],
  "forceTolerance": {...}, "momentTolerance": {...} }
```

all exact rationals (coherent units, e.g. N and N·mm). Distributed member
loads enter through their resultants at the centroid of the load (the
midpoint for a uniform load). The checker verifies `|Σ F_k| ≤ τ_F` and
`|Σ (p × F + M)_k| ≤ τ_M` about the origin for every axis `k`.

## Main definitions

* `Cert.WrenchLit`, `Cert.EquilibriumLit`, `Cert.VerifiedEquilibrium`.
* `Cert.verifyEquilibriumJson`.

## Main statements

* `Cert.VerifiedEquilibrium.abs_momentAbout_le`: the moment about **any**
  point `A` is within `τ_M + (|A₀| + |A₁| + |A₂|) τ_F`.

## Tags

certificate, equilibrium, reactions, wrench, frame, JSON
-/

open Lean

namespace EngFacts.Cert

/-- A wrench (raw): point, force, moment, three rationals each. -/
structure WrenchLit where
  /-- Point of application. -/
  point : Array RatLit
  /-- Force. -/
  force : Array RatLit
  /-- Moment; default zero. -/
  moment : Array RatLit := #[⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩]
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) static-equilibrium certificate. -/
structure EquilibriumLit where
  /-- Must be `"static-equilibrium"`. -/
  kind : String
  /-- Applied loads (and load resultants). -/
  applied : Array WrenchLit
  /-- Support reactions. -/
  reactions : Array WrenchLit
  /-- Tolerance on each component of the resultant force. -/
  forceTolerance : RatLit
  /-- Tolerance on each component of the moment about the origin. -/
  momentTolerance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified static-equilibrium certificate. -/
structure VerifiedEquilibrium where
  /-- Number of wrenches (applied and reactions). -/
  n : ℕ
  /-- All wrenches. -/
  ws : Fin n → Wrench ℚ
  /-- Number of applied wrenches (the first ones). -/
  numApplied : ℕ
  /-- Force tolerance. -/
  τF : ℚ
  /-- Moment tolerance. -/
  τM : ℚ
  /-- **Proof** of equilibrium within the tolerances. -/
  balanced : Balanced τF τM ws

/-- Moment balance about any point, with the propagated tolerance. -/
theorem VerifiedEquilibrium.abs_momentAbout_le (V : VerifiedEquilibrium) (A : Fin 3 → ℚ)
    (k : Fin 3) : |momentAbout A V.ws k| ≤ V.τM + (|A 0| + |A 1| + |A 2|) * V.τF :=
  V.balanced.abs_momentAbout_le A k

section Parse

private def parseWrench (name : String) (w : WrenchLit) : Except String (Wrench ℚ) := do
  checkVector s!"{name}.point" w.point 3
  checkVector s!"{name}.force" w.force 3
  checkVector s!"{name}.moment" w.moment 3
  pure ⟨fun k => vecEntry w.point k, fun k => vecEntry w.force k, fun k => vecEntry w.moment k⟩

/-- Validate a raw static-equilibrium certificate. -/
def verifyEquilibrium (c : EquilibriumLit) : Except String VerifiedEquilibrium := do
  unless c.kind = "static-equilibrium" do
    throw s!"kind: expected \"static-equilibrium\", got \"{c.kind}\""
  for (r, nm) in [(c.forceTolerance, "forceTolerance"), (c.momentTolerance, "momentTolerance")] do
    if r.den = 0 then throw s!"{nm}: zero denominator"
  let ap ← (c.applied.toList.zip (List.range c.applied.size)).mapM fun (w, i) =>
    parseWrench s!"applied[{i}]" w
  let re ← (c.reactions.toList.zip (List.range c.reactions.size)).mapM fun (w, i) =>
    parseWrench s!"reactions[{i}]" w
  let all := (ap ++ re).toArray
  let n := all.size
  let ws : Fin n → Wrench ℚ := fun i => all[i]
  let τF := c.forceTolerance.toRat
  let τM := c.momentTolerance.toRat
  let axis : Fin 3 → String := fun k => ["X", "Y", "Z"].getD k.val "?"
  if let some k := (List.finRange 3).find? fun k => ¬ |resultant ws k| ≤ τF then
    throw s!"force balance fails along {axis k}: |ΣF| = {|resultant ws k|} > {τF}"
  if let some k := (List.finRange 3).find? fun k => ¬ |momentAbout 0 ws k| ≤ τM then
    throw s!"moment balance about the origin fails about {axis k}: \
      |ΣM| = {|momentAbout 0 ws k|} > {τM}"
  if h : Balanced τF τM ws then pure ⟨n, ws, ap.length, τF, τM, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyEquilibrium` it. -/
def verifyEquilibriumJson (s : String) : Except String VerifiedEquilibrium := do
  let j ← Json.parse s
  let c ← fromJson? (α := EquilibriumLit) j
  verifyEquilibrium c

end Parse

end EngFacts.Cert
