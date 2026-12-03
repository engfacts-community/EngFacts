/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Civil.Frame.Equilibrium

/-!
# Plane frame certificates (JSON)

A `frame` certificate gives a plane frame, its loads, reactions and member forces, and the
strength of every member:

```json
{ "kind": "frame", "coords": [[{}, {}]], "loads": [[{}, {}, {}]], "reactions": [[{}, {}, {}]],
  "supports": [{"node": 0, "restrained": [true, true, true]}],
  "members": [{"u": 0, "v": 1, "fx": {}, "fy": {}, "ms": {}, "me": {},
               "axial": {}, "shear": {}, "bending": {}, "bound": {}}] }
```

## Main definitions

* `Cert.FrameLit`, `Cert.VerifiedFrame`, `Cert.verifyFrameJson`.

## Main statements

* `Cert.VerifiedFrame.force_x`, `force_y`: loads and reactions balance.
* `Cert.VerifiedFrame.strength`: the strength holds everywhere in every member.

## Implementation notes

Rows of `loads` and `reactions` are horizontal force, vertical force and moment
(anticlockwise). `bound` is the solver's bound of the axial force of the member: it is
checked. Reactions act only where a support restrains the node.

## Tags

certificate, frame, equilibrium, JSON
-/

open Finset Lean

namespace Englib.Cert

/-- One member of a frame (raw). -/
structure FrameMemberLit where
  /-- Start node. -/
  u : Nat
  /-- End node. -/
  v : Nat
  /-- Horizontal force at the start. -/
  fx : RatLit
  /-- Vertical force at the start. -/
  fy : RatLit
  /-- Moment at the start. -/
  ms : RatLit
  /-- Moment at the end. -/
  me : RatLit
  /-- Axial strength. -/
  axial : RatLit
  /-- Shear strength. -/
  shear : RatLit
  /-- Bending strength. -/
  bending : RatLit
  /-- Bound of the axial force. -/
  bound : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One support of a frame (raw). -/
structure FrameSupportLit where
  /-- Supported node. -/
  node : Nat
  /-- Horizontal, vertical, rotation. -/
  restrained : Array Bool
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) frame certificate. -/
structure FrameLit where
  /-- Must be `"frame"`. -/
  kind : String
  /-- Coordinates of the nodes. -/
  coords : Array (Array RatLit)
  /-- Loads of the nodes. -/
  loads : Array (Array RatLit)
  /-- Reactions of the nodes. -/
  reactions : Array (Array RatLit)
  /-- Supports. -/
  supports : Array FrameSupportLit
  /-- Members. -/
  members : Array FrameMemberLit
  deriving FromJson, ToJson, Repr

/-- A verified frame certificate. -/
structure VerifiedFrame where
  /-- Number of nodes. -/
  n : ℕ
  /-- Number of members. -/
  m : ℕ
  /-- The frame. -/
  frame : Frame n m
  /-- Forces and moments. -/
  state : Frame.State n m
  /-- Loads (horizontal, vertical, moment). -/
  load : Fin n → Fin 3 → ℚ
  /-- Reactions. -/
  reaction : Fin n → Fin 3 → ℚ
  /-- Restrained directions. -/
  restrained : Fin n → Fin 3 → Bool
  /-- Strengths. -/
  capacity : Frame.Capacity m
  /-- Each node carries its load and its reaction. -/
  applied : ∀ i, state.px i = load i 0 + reaction i 0 ∧ state.py i = load i 1 + reaction i 1 ∧
    state.pm i = load i 2 + reaction i 2
  /-- Reactions act only at supports. -/
  admissible : ∀ i k, restrained i k = false → reaction i k = 0
  /-- **Proof** of equilibrium. -/
  equilibrium : frame.Equilibrium state
  /-- **Proof** of strength. -/
  strong : frame.StrengthOK state capacity

namespace VerifiedFrame

/-- Horizontal loads and reactions balance. -/
theorem force_x (V : VerifiedFrame) : ∑ i, (V.load i 0 + V.reaction i 0) = 0 := by
  rw [← V.equilibrium.force_x]
  exact sum_congr rfl fun i _ => (V.applied i).1.symm

/-- Vertical loads and reactions balance. -/
theorem force_y (V : VerifiedFrame) : ∑ i, (V.load i 1 + V.reaction i 1) = 0 := by
  rw [← V.equilibrium.force_y]
  exact sum_congr rfl fun i _ => (V.applied i).2.1.symm

/-- **Strength everywhere in every member.** -/
theorem strength (V : VerifiedFrame) (j : Fin V.m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |V.frame.axial V.state j| / V.capacity.axial j +
      |V.frame.innerMoment V.state j t| / V.capacity.bending j ≤ 1 ∧
    |V.frame.shear V.state j| ≤ V.capacity.shear j :=
  V.frame.strength V.equilibrium V.strong j h0 h1

end VerifiedFrame

/-- Validate a raw frame certificate. -/
def verifyFrame (c : FrameLit) : Except String VerifiedFrame := do
  unless c.kind = "frame" do throw s!"kind: expected \"frame\", got \"{c.kind}\""
  let n := c.coords.size
  let m := c.members.size
  checkMatrix "coords" c.coords n 2
  checkMatrix "loads" c.loads n 3
  checkMatrix "reactions" c.reactions n 3
  if m = 0 then throw "members: none given"
  for e in c.members, j in [0:m] do
    checkVector s!"members[{j}]" #[e.fx, e.fy, e.ms, e.me, e.axial, e.shear, e.bending,
      e.bound] 8
  for s in c.supports, j in [0:c.supports.size] do
    unless s.node < n do throw s!"supports[{j}]: node {s.node} out of range (n = {n})"
    unless s.restrained.size = 3 do throw s!"supports[{j}]: expected 3 restraint flags"
  if hu : ∀ j : Fin m, c.members[j].u < n ∧ c.members[j].v < n then
    let f : Frame n m :=
      { x := fun i => entry c.coords i 0
        y := fun i => entry c.coords i 1
        start := fun j => ⟨c.members[j].u, (hu j).1⟩
        stop := fun j => ⟨c.members[j].v, (hu j).2⟩ }
    let load : Fin n → Fin 3 → ℚ := fun i k => entry c.loads i k
    let reaction : Fin n → Fin 3 → ℚ := fun i k => entry c.reactions i k
    let restrained : Fin n → Fin 3 → Bool := fun i k =>
      c.supports.any fun s => s.node == i.val && s.restrained.getD k.val false
    let st : Frame.State n m :=
      { fx := fun j => c.members[j].fx.toRat
        fy := fun j => c.members[j].fy.toRat
        ms := fun j => c.members[j].ms.toRat
        me := fun j => c.members[j].me.toRat
        px := fun i => load i 0 + reaction i 0
        py := fun i => load i 1 + reaction i 1
        pm := fun i => load i 2 + reaction i 2 }
    let cap : Frame.Capacity m :=
      { axial := fun j => c.members[j].axial.toRat
        shear := fun j => c.members[j].shear.toRat
        bending := fun j => c.members[j].bending.toRat
        bound := fun j => c.members[j].bound.toRat }
    if ha : ∀ i k, restrained i k = false → reaction i k = 0 then
      if he : f.Equilibrium st then
        for j in List.finRange m do
          unless decide (f.MemberOK st cap j) do
            throw (s!"members[{j.val}]: the strength check fails (or the length is zero, a " ++
              "strength is not positive, or the axial bound is wrong)")
        if hs : f.StrengthOK st cap then
          pure ⟨n, m, f, st, load, reaction, restrained, cap, fun _ => ⟨rfl, rfl, rfl⟩, ha, he, hs⟩
        else throw "internal error: the strength check fails"
      else throw "equilibrium fails at a member or a node"
    else throw "reactions: a reaction acts where no support restrains the node"
  else throw s!"members: a node is out of range (n = {n})"

/-- Parse a JSON string and `verifyFrame` it. -/
def verifyFrameJson (s : String) : Except String VerifiedFrame := do
  let j ← Json.parse s
  let c ← fromJson? (α := FrameLit) j
  verifyFrame c

end Englib.Cert
