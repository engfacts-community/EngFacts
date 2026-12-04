/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Mechanical.Machine.Bearing

/-!
# Bearing certificates (JSON)

A `bearing` certificate claims that a rolling bearing survives a duty made of several loads, each
for a number of turns: the share of its rated life used (`Bearing.damage`) is at most a limit,
usually 1.

```json
{ "kind": "bearing", "rating": {}, "exponent": 3, "turns": [], "load": [], "maxDamage": {} }
```

Units: `rating` and `load` in the same unit (kN); `turns` in the unit of the rated life (millions
of turns). The exponent is 3 for ball bearings and is often taken as 10/3 for rollers, which this
check does not support (whole exponents only). The rated life is statistical: some bearings fail
earlier.

## Main definitions

* `Cert.BearingLit`, `Cert.VerifiedBearing`, `Cert.verifyBearingJson`.

## Main statements

* `Cert.VerifiedBearing.within`: **the share of the life used is at most the limit**, also for any
  smaller loads.

## Tags

certificate, JSON, rolling bearing, life, duty cycle
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BearingLit where
  /-- Must be `"bearing"`. -/
  kind : String
  /-- Dynamic load rating `C`. -/
  rating : RatLit
  /-- Life exponent (3 for balls). -/
  exponent : Nat
  /-- Turns at each load (millions). -/
  turns : Array RatLit
  /-- Each load. -/
  load : Array RatLit
  /-- Largest share of the life used (usually 1). -/
  maxDamage : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive rating and loads, turns not negative, damage within the limit. -/
def BearingOk {n : ℕ} (C : ℚ) (p : ℕ) (N P : Fin n → ℚ) (D : ℚ) : Prop :=
  0 < C ∧ (∀ i, 0 ≤ N i ∧ 0 < P i) ∧ Bearing.damage C p N P ≤ D

instance {n : ℕ} (C : ℚ) (p : ℕ) (N P : Fin n → ℚ) (D : ℚ) : Decidable (BearingOk C p N P D) := by
  unfold BearingOk
  infer_instance

/-- A verified bearing certificate. -/
structure VerifiedBearing where
  /-- Number of loads. -/
  n : ℕ
  /-- Rating. -/
  C : ℚ
  /-- Exponent. -/
  p : ℕ
  /-- Turns. -/
  N : Fin n → ℚ
  /-- Loads. -/
  P : Fin n → ℚ
  /-- Limit. -/
  D : ℚ
  /-- **Proof** of the check. -/
  ok : BearingOk C p N P D

/-- **The share of the life used is at most the limit**, also for any smaller loads. -/
theorem VerifiedBearing.within (V : VerifiedBearing) {P : Fin V.n → ℚ} (h0 : ∀ i, 0 < P i)
    (h : ∀ i, P i ≤ V.P i) : Bearing.damage V.C V.p V.N P ≤ V.D := by
  obtain ⟨hC, hNP, hD⟩ := V.ok
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hD
  have hl : 0 < Bearing.life V.C V.p (V.P i) := pow_pos (div_pos hC (hNP i).2) _
  exact div_le_div_of_nonneg_left (hNP i).1 hl (Bearing.life_anti V.p hC.le (h0 i) (h i))

/-- Validate a raw `bearing` certificate. -/
def verifyBearing (c : BearingLit) : Except String VerifiedBearing := do
  unless c.kind = "bearing" do throw s!"kind: expected \"bearing\", got \"{c.kind}\""
  let n := c.load.size
  if n = 0 then throw "load: no load given"
  checkVector "turns" c.turns n
  checkVector "load" c.load n
  checkVector "data" #[c.rating, c.maxDamage] 2
  let C := c.rating.toRat
  let p := c.exponent
  let D := c.maxDamage.toRat
  let N : Fin n → ℚ := fun i => vecEntry c.turns i
  let P : Fin n → ℚ := fun i => vecEntry c.load i
  if h : BearingOk C p N P D then pure ⟨n, C, p, N, P, D, h⟩
  else
    unless decide (0 < C) do throw "rating: must be positive"
    for i in List.finRange n do
      unless decide (0 ≤ N i ∧ 0 < P i) do
        throw s!"load {i.val + 1}: the turns must not be negative and the load must be positive"
    throw s!"the duty uses {showDec (100 * Bearing.damage C p N P) 1} % of the rated life, more \
      than {showDec (100 * D) 1} %"

/-- Parse a JSON string and `verifyBearing` it. -/
def verifyBearingJson (s : String) : Except String VerifiedBearing := do
  let j ← Json.parse s
  let c ← fromJson? (α := BearingLit) j
  verifyBearing c

end Englib.Cert
