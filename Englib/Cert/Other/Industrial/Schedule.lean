/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Other.Industrial.Schedule

/-!
# Schedule certificates (JSON)

A `schedule` certificate claims that a plan is possible and that no plan is shorter.

```json
{ "kind": "schedule", "duration": [{}], "before": [[0, 1]], "start": [{}], "finish": {},
  "critical": [0, 1] }
```

## Main definitions

* `Cert.ScheduleLit`, `Cert.VerifiedSchedule`, `Cert.verifyScheduleJson`.

## Main statements

* `Cert.VerifiedSchedule.shortest`: what is proved.

## Implementation notes

Tasks are numbered from 0. Workers and machines are not limited.

## Tags

certificate, JSON, critical path
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ScheduleLit where
  /-- Must be `"schedule"`. -/
  kind : String
  /-- Durations. -/
  duration : Array RatLit
  /-- Pairs of dependent tasks. -/
  before : Array (Array Nat)
  /-- Starts. -/
  start : Array RatLit
  /-- End of the plan. -/
  finish : RatLit
  /-- Chain of tasks as long as the plan. -/
  critical : Array Nat
  deriving FromJson, ToJson, Repr

/-- A verified schedule certificate. -/
structure VerifiedSchedule where
  /-- Number of tasks. -/
  n : ℕ
  /-- The project. -/
  project : Industrial.Project n
  /-- Starts. -/
  start : Fin n → ℚ
  /-- End of the plan. -/
  finish : ℚ
  /-- The chain. -/
  critical : List (Fin n)
  /-- **Proof** of the check. -/
  ok : project.Check start finish critical

/-- **The plan is possible.** -/
theorem VerifiedSchedule.feasible (V : VerifiedSchedule) :
    V.project.Feasible V.start V.finish := V.ok.2.2.1

/-- **No plan is shorter.** -/
theorem VerifiedSchedule.shortest (V : VerifiedSchedule) {s : Fin V.n → ℚ} {f : ℚ}
    (hs : V.project.Feasible s f) : V.finish ≤ f := Industrial.Project.shortest V.ok hs

/-- Validate a raw `schedule` certificate. -/
def verifySchedule (c : ScheduleLit) : Except String VerifiedSchedule := do
  unless c.kind = "schedule" do throw s!"kind: expected \"schedule\", got \"{c.kind}\""
  let n := c.duration.size
  checkVector "duration" c.duration n
  checkVector "start" c.start n
  checkVector "finish" #[c.finish] 1
  let task (what : String) (i : Nat) : Except String (Fin n) :=
    if h : i < n then pure ⟨i, h⟩ else throw s!"{what}: there is no task {i}"
  let before ← c.before.toList.mapM fun e => do
    unless e.size = 2 do throw "before: each entry must be a pair"
    pure (← task "before" (e.getD 0 0), ← task "before" (e.getD 1 0))
  let critical ← c.critical.toList.mapM (task "critical")
  let p : Industrial.Project n := ⟨fun i => vecEntry c.duration i, before⟩
  let start : Fin n → ℚ := fun i => vecEntry c.start i
  let finish := c.finish.toRat
  if h : p.Check start finish critical then pure ⟨n, p, start, finish, critical, h⟩
  else
    if let some i := (List.finRange n).find? fun i => decide (p.duration i < 0 ∨ start i < 0) then
      throw s!"task {i}: a duration or a start is negative"
    if let some i := (List.finRange n).find? fun i =>
        decide (finish < start i + p.duration i) then
      throw s!"task {i} ends after the end of the plan"
    if let some e := before.find? fun e => decide (start e.2 < start e.1 + p.duration e.1) then
      throw s!"task {e.2} starts before task {e.1} ends"
    unless decide (p.Path critical) do throw "critical: two tasks in a row are not dependent"
    throw s!"critical: the chain takes {p.chain critical}, not {finish}"

/-- Parse a JSON string and `verifySchedule` it. -/
def verifyScheduleJson (s : String) : Except String VerifiedSchedule := do
  let j ← Json.parse s
  let c ← fromJson? (α := ScheduleLit) j
  verifySchedule c

end Englib.Cert
