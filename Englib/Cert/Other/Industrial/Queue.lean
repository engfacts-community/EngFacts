/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Other.Industrial.Queue

/-!
# Queue certificates (JSON)

A `queue` certificate claims that a waiting line with few places loses few customers.

```json
{ "kind": "queue", "arrive": {}, "serve": {}, "places": {}, "lost": {} }
```

## Main definitions

* `Cert.QueueLit`, `Cert.VerifiedQueue`, `Cert.verifyQueueJson`.

## Main statements

* `Cert.VerifiedQueue.lost_le`: what is proved.

## Implementation notes

One server, random arrivals and services, steady state.

## Tags

certificate, JSON, queue
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure QueueLit where
  /-- Must be `"queue"`. -/
  kind : String
  /-- Largest arrival rate. -/
  arrive : RatLit
  /-- Smallest service rate. -/
  serve : RatLit
  /-- Places, the one being served included. -/
  places : Nat
  /-- Largest allowed share of customers lost. -/
  lost : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified queue certificate. -/
structure VerifiedQueue where
  /-- The data. -/
  data : Queue.Line
  /-- **Proof** of the check. -/
  ok : data.Check

/-- **The share of customers lost is at most the limit.** -/
theorem VerifiedQueue.lost_le (V : VerifiedQueue) {l m : ℝ} {p : ℕ → ℝ} (h0 : 0 ≤ l)
    (hl : l ≤ V.data.arrive) (hm : (V.data.serve : ℝ) ≤ m)
    (hp : Queue.IsSteady l m V.data.places p) : p V.data.places ≤ V.data.lost :=
  Queue.Line.lost_le V.ok h0 hl hm hp

/-- Validate a raw `queue` certificate. -/
def verifyQueue (c : QueueLit) : Except String VerifiedQueue := do
  unless c.kind = "queue" do throw s!"kind: expected \"queue\", got \"{c.kind}\""
  checkVector "data" #[c.arrive, c.serve, c.lost] 3
  let p : Queue.Line := ⟨c.arrive.toRat, c.serve.toRat, c.places, c.lost.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 ≤ p.arrive ∧ 0 < p.serve) do throw "data: a rate has the wrong sign"
    throw s!"the share lost is {p.share}, more than {p.lost}"

/-- Parse a JSON string and `verifyQueue` it. -/
def verifyQueueJson (s : String) : Except String VerifiedQueue := do
  let j ← Json.parse s
  let c ← fromJson? (α := QueueLit) j
  verifyQueue c

end Englib.Cert
