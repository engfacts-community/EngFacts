/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Mechanical.Nuclear.DoseLimits

/-!
# Worker dose certificates (JSON)

A `worker-dose` certificate gives the monthly doses of a worker, in mSv,
and claims that they respect a regulation in `Nuclear.doseRegulations`, chosen by country
(ISO 3166-1 two-letter code) and name:

```json
{ "kind": "worker-dose", "country": "FR", "law": "code-travail-dose-v1",
  "reading": "any-day", "group": "adult",
  "wholeBody": [...], "skin": [...], "extremities": [...], "lens": [...],
  "unborn": {...} }
```

Oldest month first; the four lists have the same length. `unborn` is optional.

## Main definitions

* `Cert.WorkerDoseLit`, `Cert.VerifiedWorkerDose`, `Cert.verifyWorkerDoseJson`.

## Main statements

* `Cert.VerifiedWorkerDose.compliesGiven`: compliance of every worker whose
  doses the totals bound.

## Tags

certificate, radiation protection, dose limit, regulation, JSON
-/

open Lean

namespace EngFacts.Cert

open Nuclear

/-- Raw (untrusted) worker dose certificate. Doses in mSv. -/
structure WorkerDoseLit where
  /-- Must be `"worker-dose"`. -/
  kind : String
  /-- ISO 3166-1 two-letter code. -/
  country : String
  /-- Name of a regulation of that country. -/
  law : String
  /-- `"calendar-months"` or `"any-day"`. -/
  reading : String
  /-- `"adult"` or `"young"` (at least sixteen, under eighteen). -/
  group : String
  /-- Monthly effective dose. -/
  wholeBody : Array RatLit
  /-- Monthly equivalent dose of the most exposed 1 cm² of skin. -/
  skin : Array RatLit
  /-- Monthly equivalent dose of the extremities. -/
  extremities : Array RatLit
  /-- Monthly equivalent dose of the lens of the eye. -/
  lens : Array RatLit
  /-- Dose of the unborn child, from declaration to birth. -/
  unborn : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- A verified worker dose certificate. -/
structure VerifiedWorkerDose where
  /-- The regulation. -/
  regulation : DoseRegulation
  /-- Monthly totals. -/
  totals : Totals
  /-- Reading of "consecutive months". -/
  reading : Reading
  /-- Age group. -/
  group : AgeGroup
  /-- Dose of the unborn child. -/
  unborn : Option ℚ
  /-- **Proof** of the check. -/
  ok : totals.Check regulation reading group unborn

/-- Every worker whose doses the totals bound complies, except for the
evidence the regulation needs. -/
theorem VerifiedWorkerDose.compliesGiven (V : VerifiedWorkerDose) {Area : Type} (w : Worker Area)
    (hg : w.group = V.group) (hu : w.unborn = V.unborn) (hT : V.totals.Bounds w) :
    (V.regulation.rule Area V.reading).CompliesGiven V.regulation.evidence w :=
  Totals.compliesGiven (hg ▸ hu ▸ V.ok) hT

section Parse

private def parseDoses (name : String) (a : Array RatLit) (n : ℕ) : Except String (List ℚ) := do
  checkVector name a n
  let l := a.toList.map RatLit.toRat
  if l.any (· < 0) then throw s!"{name}: negative dose"
  pure l

private def checkLimit (n : ℕ) (r : Reading) (article name : String) (limit : ℚ) (l : List ℚ) :
    Except String Unit := do
  unless decide (MonthsOK n r limit l) do
    throw s!"{article}: {name} exceeds {limit} mSv over {r.span n} months \
      (see the reading of \"consecutive months\")"

private def checkLimits (n : ℕ) (r : Reading) (article : String) (L : DoseLimits) (T : Totals) :
    Except String Unit := do
  checkLimit n r article "wholeBody" L.wholeBody T.wholeBody
  checkLimit n r article "skin" L.skinExtremities T.skin
  checkLimit n r article "extremities" L.skinExtremities T.extremities
  checkLimit n r article "lens" L.lens T.lens

/-- Validate a raw worker dose certificate. -/
def verifyWorkerDose (c : WorkerDoseLit) : Except String VerifiedWorkerDose := do
  unless c.kind = "worker-dose" do
    throw s!"kind: expected \"worker-dose\", got \"{c.kind}\""
  if (Country.parse? c.country).isNone then
    throw s!"country: \"{c.country}\" is not an ISO 3166-1 two-letter code"
  let some R := DoseRegulation.find? c.country c.law
    | throw s!"law: no regulation \"{c.law}\" of {c.country} (known: \
        {doseRegulations.map fun R => s!"{R.country.code} {R.name}"})"
  let r ← match c.reading with
    | "calendar-months" => pure Reading.calendarMonths
    | "any-day" => pure Reading.anyDay
    | s => throw s!"reading: unknown \"{s}\" (known: \"calendar-months\", \"any-day\")"
  let g ← match c.group with
    | "adult" => pure AgeGroup.adult
    | "young" => pure AgeGroup.young
    | s => throw s!"group: unknown \"{s}\" (known: \"adult\", \"young\")"
  let n := c.wholeBody.size
  if n = 0 then throw "wholeBody: no month recorded"
  let T : Totals := ⟨← parseDoses "wholeBody" c.wholeBody n, ← parseDoses "skin" c.skin n,
    ← parseDoses "extremities" c.extremities n, ← parseDoses "lens" c.lens n⟩
  let u ← c.unborn.mapM fun x => do
    if x.den = 0 then throw "unborn: zero denominator"
    if x.toRat < 0 then throw "unborn: negative dose"
    if let some v := R.unborn then
      unless decide (v.OK x.toRat) do
        throw s!"{v.limitRef.clause}: unborn must be {if v.strict then "below" else "at most"} \
          {v.limit} mSv"
    pure x.toRat
  for v in R.limits do
    if v.Covers g then checkLimits R.months r v.ref.clause v.limits T
  if h : T.Check R r g u then pure ⟨R, T, r, g, u, h⟩ else throw "certificate invalid"

/-- Parse a JSON string and `verifyWorkerDose` it. -/
def verifyWorkerDoseJson (s : String) : Except String VerifiedWorkerDose := do
  let j ← Json.parse s
  let c ← fromJson? (α := WorkerDoseLit) j
  verifyWorkerDose c

end Parse

end EngFacts.Cert
