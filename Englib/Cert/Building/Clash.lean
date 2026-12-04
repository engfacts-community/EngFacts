/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Building.Clash

/-!
# Clash certificates (JSON)

A `clash` certificate gives boxes (the bounding boxes of the elements of a building model) and the
list of pairs that clash. The checker accepts it only if the list is exactly right: no clash is
missing and none is listed by mistake.

```json
{ "kind": "clash", "lo": [[], ...], "hi": [[], ...], "clashes": [[0, 3], ...] }
```

`lo` and `hi` hold the lowest and highest corner of each box (three coordinates, m). Boxes are
numbered from 0 in the order given; each pair is listed once.

## Main definitions

* `Cert.ClashLit`, `Cert.VerifiedClash`, `Cert.verifyClashJson`.

## Main statements

* `Cert.VerifiedClash.complete`: **two boxes not listed share no point**.
* `Cert.VerifiedClash.sound`: two boxes listed do share a point.

## Tags

certificate, JSON, BIM, clash detection
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ClashLit where
  /-- Must be `"clash"`. -/
  kind : String
  /-- Lowest corner of each box. -/
  lo : Array (Array RatLit)
  /-- Highest corner of each box. -/
  hi : Array (Array RatLit)
  /-- Pairs of boxes that clash. -/
  clashes : Array (Array Nat)
  deriving FromJson, ToJson, Repr

/-- The check: boxes well formed, and the list is exactly the overlapping pairs. -/
def ClashOk {n : ℕ} (box : Fin n → Clash.Box ℚ) (pairs : List (ℕ × ℕ)) : Prop :=
  (∀ i k, (box i).lo k ≤ (box i).hi k) ∧
    ∀ i j : Fin n, i < j → (Clash.Overlap (box i) (box j) ↔ (i.val, j.val) ∈ pairs)

instance {n : ℕ} (box : Fin n → Clash.Box ℚ) (pairs : List (ℕ × ℕ)) :
    Decidable (ClashOk box pairs) := by
  unfold ClashOk
  infer_instance

/-- A verified clash certificate. -/
structure VerifiedClash where
  /-- Number of boxes. -/
  n : ℕ
  /-- The boxes. -/
  box : Fin n → Clash.Box ℚ
  /-- The pairs listed, smaller number first. -/
  pairs : List (ℕ × ℕ)
  /-- **Proof** of the check. -/
  ok : ClashOk box pairs

/-- **Two boxes not listed share no point.** -/
theorem VerifiedClash.complete (V : VerifiedClash) {i j : Fin V.n} (hij : i < j)
    (h : (i.val, j.val) ∉ V.pairs) : ¬ ∃ p, Clash.Mem p (V.box i) ∧ Clash.Mem p (V.box j) :=
  Clash.not_overlap fun ho => h ((V.ok.2 i j hij).1 ho)

/-- Two boxes listed do share a point. -/
theorem VerifiedClash.sound (V : VerifiedClash) {i j : Fin V.n} (hij : i < j)
    (h : (i.val, j.val) ∈ V.pairs) : ∃ p, Clash.Mem p (V.box i) ∧ Clash.Mem p (V.box j) :=
  Clash.overlap_common (V.ok.1 i) (V.ok.1 j) ((V.ok.2 i j hij).2 h)

/-- Validate a raw `clash` certificate. -/
def verifyClash (c : ClashLit) : Except String VerifiedClash := do
  unless c.kind = "clash" do throw s!"kind: expected \"clash\", got \"{c.kind}\""
  let n := c.lo.size
  checkMatrix "lo" c.lo n 3
  checkMatrix "hi" c.hi n 3
  let pairs ← c.clashes.toList.mapM fun p => do
    unless p.size = 2 do throw "clashes: each pair must have two numbers"
    let a := p.getD 0 0
    let b := p.getD 1 0
    unless a < n ∧ b < n ∧ a ≠ b do throw s!"clashes: [{a}, {b}] is not a pair of boxes"
    pure (min a b, max a b)
  let box (i : Fin n) : Clash.Box ℚ := ⟨fun k => entry c.lo i k, fun k => entry c.hi i k⟩
  if h : ClashOk box pairs then pure ⟨n, box, pairs, h⟩
  else
    for i in List.finRange n do
      unless decide (∀ k, (box i).lo k ≤ (box i).hi k) do
        throw s!"box {i.val}: a lowest corner is above the highest one"
    for i in List.finRange n do
      for j in List.finRange n do
        if i < j then
          if decide (Clash.Overlap (box i) (box j)) && !decide ((i.val, j.val) ∈ pairs) then
            throw s!"boxes {i.val} and {j.val} clash but are not listed"
          if !decide (Clash.Overlap (box i) (box j)) && decide ((i.val, j.val) ∈ pairs) then
            throw s!"boxes {i.val} and {j.val} are listed but do not clash"
    throw "the list of clashes is not right"

/-- Parse a JSON string and `verifyClash` it. -/
def verifyClashJson (s : String) : Except String VerifiedClash := do
  let j ← Json.parse s
  let c ← fromJson? (α := ClashLit) j
  verifyClash c

end Englib.Cert
