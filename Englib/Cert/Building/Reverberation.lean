/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Building.Reverberation

/-!
# Reverberation certificates (JSON)

A `reverberation` certificate claims that the echo of a room dies away fast enough: its
reverberation time (Sabine's formula, `Reverberation.sabine`) is at most a target.

```json
{ "kind": "reverberation", "volume": {}, "coefficient": [], "area": [], "maxTime": {} }
```

Units: m³, no unit (from 0 to 1), m², s. One coefficient and one area per surface. Sabine's formula
suits rooms with a uniform sound field and little absorption; it is not a full acoustic study.

## Main definitions

* `Cert.ReverbLit`, `Cert.VerifiedReverb`, `Cert.verifyReverbJson`.

## Main statements

* `Cert.VerifiedReverb.within`: **the reverberation time is at most the target**, also when any
  surface absorbs more.

## Tags

certificate, JSON, room acoustics, reverberation time, Sabine
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ReverbLit where
  /-- Must be `"reverberation"`. -/
  kind : String
  /-- Volume of the room (m³). -/
  volume : RatLit
  /-- Absorption coefficient of each surface (0 to 1). -/
  coefficient : Array RatLit
  /-- Area of each surface (m²). -/
  area : Array RatLit
  /-- Longest reverberation time allowed (s). -/
  maxTime : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: values in range, and the time within the target. -/
def ReverbOk {n : ℕ} (V : ℚ) (α S : Fin n → ℚ) (T : ℚ) : Prop :=
  0 ≤ V ∧ (∀ i, 0 ≤ α i ∧ α i ≤ 1 ∧ 0 ≤ S i) ∧ 0 < Reverberation.absorption α S ∧
    Reverberation.time Reverberation.sabine V (Reverberation.absorption α S) ≤ T

instance {n : ℕ} (V : ℚ) (α S : Fin n → ℚ) (T : ℚ) : Decidable (ReverbOk V α S T) := by
  unfold ReverbOk
  infer_instance

/-- A verified reverberation certificate. -/
structure VerifiedReverb where
  /-- Number of surfaces. -/
  n : ℕ
  /-- Volume. -/
  V : ℚ
  /-- Coefficients. -/
  α : Fin n → ℚ
  /-- Areas. -/
  S : Fin n → ℚ
  /-- Target. -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : ReverbOk V α S T

/-- **The reverberation time is at most the target**, also when any surface absorbs more. -/
theorem VerifiedReverb.within (V : VerifiedReverb) {α : Fin V.n → ℚ} (h : ∀ i, V.α i ≤ α i) :
    Reverberation.time Reverberation.sabine V.V (Reverberation.absorption α V.S) ≤ V.T := by
  obtain ⟨hV, hS, hA, hT⟩ := V.ok
  refine le_trans (Reverberation.time_anti ?_ hA
    (Reverberation.absorption_mono (fun i => (hS i).2.2) h)) hT
  exact mul_nonneg (by norm_num [Reverberation.sabine]) hV

/-- Validate a raw `reverberation` certificate. -/
def verifyReverb (c : ReverbLit) : Except String VerifiedReverb := do
  unless c.kind = "reverberation" do
    throw s!"kind: expected \"reverberation\", got \"{c.kind}\""
  let n := c.area.size
  if n = 0 then throw "area: no surface given"
  checkVector "coefficient" c.coefficient n
  checkVector "area" c.area n
  checkVector "data" #[c.volume, c.maxTime] 2
  let V := c.volume.toRat
  let T := c.maxTime.toRat
  let α : Fin n → ℚ := fun i => vecEntry c.coefficient i
  let S : Fin n → ℚ := fun i => vecEntry c.area i
  if h : ReverbOk V α S T then pure ⟨n, V, α, S, T, h⟩
  else
    unless decide (0 ≤ V) do throw "volume: must not be negative"
    for i in List.finRange n do
      unless decide (0 ≤ α i ∧ α i ≤ 1) do
        throw s!"surface {i.val + 1}: the coefficient must be between 0 and 1"
      unless decide (0 ≤ S i) do throw s!"surface {i.val + 1}: the area must not be negative"
    let A := Reverberation.absorption α S
    unless decide (0 < A) do throw "the room absorbs nothing: the time would be infinite"
    throw s!"the reverberation time is {showDec (Reverberation.time Reverberation.sabine V A) 2} \
      s, above {showDec T 2} s; the absorption must be at least \
      {showDecUp (Reverberation.sabine * V / T) 1} m² (now {showDec A 1} m²)"

/-- Parse a JSON string and `verifyReverb` it. -/
def verifyReverbJson (s : String) : Except String VerifiedReverb := do
  let j ← Json.parse s
  let c ← fromJson? (α := ReverbLit) j
  verifyReverb c

end Englib.Cert
