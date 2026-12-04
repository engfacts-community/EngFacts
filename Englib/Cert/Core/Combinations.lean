/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.Envelope

/-!
# Load combination certificates (JSON)

A `combinations` certificate claims that a linear structure holds under every combination of
actions. For each check point `j` (a section, a member, a joint) and each action `i` (dead load,
live load, wind), `effects[j][i]` is the result of the action alone (from a linear analysis). Each
action enters with a factor between `low[i]` and `high[i]`.

```json
{ "kind": "combinations", "effects": [[]], "low": [], "high": [], "capacity": [] }
```

The factor ranges come from the standard followed; the capacities from the design checks of each
point (the same capacity in both directions).

## Main definitions

* `Cert.CombinationsLit`, `Cert.VerifiedCombinations`, `Cert.verifyCombinationsJson`.

## Main statements

* `Cert.VerifiedCombinations.holds`: **for every combination and every point,
  `|∑ γᵢ aⱼᵢ| ≤ Cⱼ`**.

## Tags

certificate, JSON, load combination, envelope, partial factors
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CombinationsLit where
  /-- Must be `"combinations"`. -/
  kind : String
  /-- Effect of each action alone at each point (points × actions). -/
  effects : Array (Array RatLit)
  /-- Lowest factor of each action. -/
  low : Array RatLit
  /-- Highest factor of each action. -/
  high : Array RatLit
  /-- Capacity at each point. -/
  capacity : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified load combination certificate. -/
structure VerifiedCombinations where
  /-- Points. -/
  p : ℕ
  /-- Actions. -/
  a : ℕ
  /-- Effects. -/
  E : Fin p → Fin a → ℚ
  /-- Lowest factors. -/
  lo : Fin a → ℚ
  /-- Highest factors. -/
  hi : Fin a → ℚ
  /-- Capacities. -/
  C : Fin p → ℚ
  /-- **Proof** of the check. -/
  ok : ∀ j, Envelope.worst lo hi (E j) ≤ C j ∧ -C j ≤ Envelope.best lo hi (E j)

/-- **For every combination and every point, `|∑ γᵢ aⱼᵢ| ≤ Cⱼ`.** -/
theorem VerifiedCombinations.holds (V : VerifiedCombinations) {γ : Fin V.a → ℚ}
    (hγ : Envelope.InBox V.lo V.hi γ) (j : Fin V.p) : |∑ i, γ i * V.E j i| ≤ V.C j := by
  rw [abs_le]
  exact ⟨(V.ok j).2.trans (Envelope.best_le hγ), (Envelope.le_worst hγ).trans (V.ok j).1⟩

/-- Validate a raw `combinations` certificate. -/
def verifyCombinations (c : CombinationsLit) : Except String VerifiedCombinations := do
  unless c.kind = "combinations" do throw s!"kind: expected \"combinations\", got \"{c.kind}\""
  let p := c.capacity.size
  let a := c.low.size
  if p = 0 ∨ a = 0 then throw "capacity, low: no point or no action given"
  checkMatrix "effects" c.effects p a
  checkVector "low" c.low a
  checkVector "high" c.high a
  checkVector "capacity" c.capacity p
  let E : Fin p → Fin a → ℚ := fun j i => entry c.effects j i
  let lo : Fin a → ℚ := fun i => vecEntry c.low i
  let hi : Fin a → ℚ := fun i => vecEntry c.high i
  let C : Fin p → ℚ := fun j => vecEntry c.capacity j
  for i in List.finRange a do
    unless decide (lo i ≤ hi i) do throw s!"action {i.val + 1}: low is above high"
  if h : ∀ j, Envelope.worst lo hi (E j) ≤ C j ∧ -C j ≤ Envelope.best lo hi (E j) then
    pure ⟨p, a, E, lo, hi, C, h⟩
  else
    for j in List.finRange p do
      let w := max (Envelope.worst lo hi (E j)) (-Envelope.best lo hi (E j))
      unless decide (w ≤ C j) do
        throw s!"point {j.val + 1}: the worst combination gives {showDecUp w 3}; the capacity is {
          showDec (C j) 3}"
    throw "a point fails the check"

/-- Parse a JSON string and `verifyCombinations` it. -/
def verifyCombinationsJson (s : String) : Except String VerifiedCombinations := do
  let j ← Json.parse s
  let c ← fromJson? (α := CombinationsLit) j
  verifyCombinations c

end Englib.Cert
