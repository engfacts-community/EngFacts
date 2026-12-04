/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Core.LogBounds
import Englib.EnvironmentalBiotech.Bioremediation

/-!
# Remediation certificates (JSON)

A `remediation` certificate claims that a pollutant that decays at the first-order rate `k` (by
microbes, for example) falls below a target by the time `t`: `C₀ e^(-k t) ≤ Ct`.

```json
{ "kind": "remediation", "start": {}, "target": {}, "rate": {}, "time": {} }
```

Units: mg/kg (or mg/L), the same, 1/day, days. The rate comes from tests on the site. The check
uses exact bounds of the logarithm (`LogBounds`), so it needs no floating point.

## Main definitions

* `Cert.RemediationLit`, `Cert.VerifiedRemediation`, `Cert.verifyRemediationJson`.

## Main statements

* `Cert.VerifiedRemediation.reached`: **at the time `t`, and at any later time, the level is at
  most the target**.

## Tags

certificate, JSON, bioremediation, first-order decay, logarithm
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RemediationLit where
  /-- Must be `"remediation"`. -/
  kind : String
  /-- Level at the start. -/
  start : RatLit
  /-- Target level. -/
  target : RatLit
  /-- Decay rate (1/day). -/
  rate : RatLit
  /-- Time (days). -/
  time : RatLit
  deriving FromJson, ToJson, Repr

/-- Number of terms of the logarithm series used by the check. -/
def remediationTerms : ℕ := 30

/-- The check: an upper bound of `log (C₀ / Ct)` is at most `k t`. -/
def RemediationOk (C₀ Ct k t : ℚ) : Prop :=
  0 < C₀ ∧ 0 < Ct ∧ 0 ≤ k ∧ LogBounds.Ok (C₀ / Ct) (LogBounds.choose (C₀ / Ct)) ∧
    LogBounds.hi (C₀ / Ct) (LogBounds.choose (C₀ / Ct)) remediationTerms ≤ k * t

instance (C₀ Ct k t : ℚ) : Decidable (RemediationOk C₀ Ct k t) := by
  unfold RemediationOk
  infer_instance

/-- A verified remediation certificate. -/
structure VerifiedRemediation where
  /-- Start level. -/
  C₀ : ℚ
  /-- Target. -/
  Ct : ℚ
  /-- Rate. -/
  k : ℚ
  /-- Time. -/
  t : ℚ
  /-- **Proof** of the check. -/
  ok : RemediationOk C₀ Ct k t

/-- **At the time `t`, and at any later time, the level is at most the target.** -/
theorem VerifiedRemediation.reached (V : VerifiedRemediation) {s : ℝ} (hs : (V.t : ℝ) ≤ s) :
    Bioremediation.conc V.C₀ V.k s ≤ V.Ct := by
  obtain ⟨h0, ht, hk, hok, hhi⟩ := V.ok
  have hlog := (LogBounds.mem hok remediationTerms).2
  have hhi' : ((LogBounds.hi (V.C₀ / V.Ct) (LogBounds.choose (V.C₀ / V.Ct)) remediationTerms : ℚ)
      : ℝ) ≤ (V.k : ℝ) * V.t := by exact_mod_cast hhi
  have h0' : (0 : ℝ) < V.C₀ := by exact_mod_cast h0
  have ht' : (0 : ℝ) < V.Ct := by exact_mod_cast ht
  have hq : (0 : ℝ) < ((V.C₀ / V.Ct : ℚ) : ℝ) := by exact_mod_cast div_pos h0 ht
  have h1 := (Real.log_le_iff_le_exp hq).1 (hlog.trans hhi')
  push_cast at h1
  rw [div_le_iff₀ ht'] at h1
  refine le_trans (Bioremediation.conc_anti h0'.le (by exact_mod_cast hk) hs) ?_
  unfold Bioremediation.conc
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Validate a raw `remediation` certificate. -/
def verifyRemediation (c : RemediationLit) : Except String VerifiedRemediation := do
  unless c.kind = "remediation" do throw s!"kind: expected \"remediation\", got \"{c.kind}\""
  checkVector "data" #[c.start, c.target, c.rate, c.time] 4
  let C₀ := c.start.toRat
  let Ct := c.target.toRat
  let k := c.rate.toRat
  let t := c.time.toRat
  if h : RemediationOk C₀ Ct k t then pure ⟨C₀, Ct, k, t, h⟩
  else
    unless decide (0 < C₀ ∧ 0 < Ct) do throw "start, target: must be positive"
    unless decide (0 < k) do throw "rate: must be positive, or the level never falls"
    let q := C₀ / Ct
    unless decide (LogBounds.Ok q (LogBounds.choose q)) do
      throw "start, target: the ratio is out of range of the logarithm bounds"
    let hi := LogBounds.hi q (LogBounds.choose q) remediationTerms
    throw s!"the target may not be reached at {showDec t 1} days; it is surely reached by \
      {showDecUp (hi / k) 1} days"

/-- Parse a JSON string and `verifyRemediation` it. -/
def verifyRemediationJson (s : String) : Except String VerifiedRemediation := do
  let j ← Json.parse s
  let c ← fromJson? (α := RemediationLit) j
  verifyRemediation c

end Englib.Cert
