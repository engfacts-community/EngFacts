/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.EnvironmentalBiotech.Compost

/-!
# Compost certificates (JSON)

A `compost` certificate claims that the C:N ratio of a mix lies in a target range.

```json
{ "kind": "compost", "mass": [], "carbon": [], "nitrogen": [], "low": {}, "high": {} }
```

One `mass` (kg) and one `carbon` and `nitrogen` fraction per ingredient. The range comes from the
guide followed.

## Main definitions

* `Cert.CompostLit`, `Cert.VerifiedCompost`, `Cert.verifyCompostJson`.

## Main statements

* `Cert.VerifiedCompost.in_range`: **the ratio lies between `low` and `high`**.
* `Cert.VerifiedCompost.balance`: the carbon over the high ratio does not exceed the nitrogen.

## Tags

certificate, JSON, compost, carbon to nitrogen ratio
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CompostLit where
  /-- Must be `"compost"`. -/
  kind : String
  /-- Mass of each ingredient (kg). -/
  mass : Array RatLit
  /-- Carbon fraction of each ingredient. -/
  carbon : Array RatLit
  /-- Nitrogen fraction of each ingredient. -/
  nitrogen : Array RatLit
  /-- Lowest ratio. -/
  low : RatLit
  /-- Highest ratio. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified compost certificate. -/
structure VerifiedCompost where
  /-- Number of ingredients. -/
  k : ℕ
  /-- Masses. -/
  m : Fin k → ℚ
  /-- Carbon fractions. -/
  c : Fin k → ℚ
  /-- Nitrogen fractions. -/
  n : Fin k → ℚ
  /-- Lowest ratio. -/
  lo : ℚ
  /-- Highest ratio. -/
  hi : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < ∑ i, m i * n i ∧ lo ≤ Compost.ratio m c n ∧ Compost.ratio m c n ≤ hi

/-- **The ratio lies between `low` and `high`.** -/
theorem VerifiedCompost.in_range (V : VerifiedCompost) :
    V.lo ≤ Compost.ratio V.m V.c V.n ∧ Compost.ratio V.m V.c V.n ≤ V.hi :=
  V.ok.2

/-- The balance against the highest ratio is not positive. -/
theorem VerifiedCompost.balance (V : VerifiedCompost) :
    ∑ i, V.m i * (V.c i - V.hi * V.n i) ≤ 0 :=
  (Compost.le_iff V.ok.1).1 V.ok.2.2

/-- Validate a raw `compost` certificate. -/
def verifyCompost (c : CompostLit) : Except String VerifiedCompost := do
  unless c.kind = "compost" do throw s!"kind: expected \"compost\", got \"{c.kind}\""
  let k := c.mass.size
  if k = 0 then throw "mass: no ingredient given"
  checkVector "mass" c.mass k
  checkVector "carbon" c.carbon k
  checkVector "nitrogen" c.nitrogen k
  checkVector "range" #[c.low, c.high] 2
  let m : Fin k → ℚ := fun i => vecEntry c.mass i
  let C : Fin k → ℚ := fun i => vecEntry c.carbon i
  let N : Fin k → ℚ := fun i => vecEntry c.nitrogen i
  let lo := c.low.toRat
  let hi := c.high.toRat
  if h : 0 < ∑ i, m i * N i ∧ lo ≤ Compost.ratio m C N ∧ Compost.ratio m C N ≤ hi then
    pure ⟨k, m, C, N, lo, hi, h⟩
  else
    unless decide (0 < ∑ i, m i * N i) do throw "the mix holds no nitrogen"
    throw s!"the C:N ratio is {showDec (Compost.ratio m C N) 2}; the range is {showDec lo 2} to {
      showDec hi 2}"

/-- Parse a JSON string and `verifyCompost` it. -/
def verifyCompostJson (s : String) : Except String VerifiedCompost := do
  let j ← Json.parse s
  let c ← fromJson? (α := CompostLit) j
  verifyCompost c

end Englib.Cert
