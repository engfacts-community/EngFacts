/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Plane frames: beams joined rigidly

## Main definitions

* `Frame`: nodes and straight members of a plane frame, with exact coordinates.
* `Frame.State`: forces and moments at the start of each member, moments at the end.
* `Frame.Equilibrium`: balance of every member and every node.
* `Frame.Capacity`, `Frame.StrengthOK`: strength of the members.

## Main statements

* `Frame.Equilibrium.force_x`, `force_y`, `moment`: **loads and reactions balance**.
* `Frame.abs_innerMoment_le`: the largest moment of a member is at one of its ends.
* `Frame.strength`: the exact check bounds axial force, shear and moment **everywhere in
  every member**, over the real numbers.

## Implementation notes

Loads act at nodes: put a node where a load acts. Lengths may be irrational; the checks use
only their squares. An equilibrium within the strength is not the elastic state. For ductile
members, the static theorem of plasticity says that the frame carries the loads: **that
theorem and ductility are evidence here**. Buckling, deflections, joints and the effect of
deflections on the forces (second order) are not covered.

## Tags

frame, rigid joint, equilibrium, static theorem, interaction
-/

open Finset

namespace Englib

/-- A plane frame with `n` nodes and `m` members. -/
structure Frame (n m : ℕ) where
  /-- Horizontal coordinates. -/
  x : Fin n → ℚ
  /-- Vertical coordinates. -/
  y : Fin n → ℚ
  /-- Start node of each member. -/
  start : Fin m → Fin n
  /-- End node of each member. -/
  stop : Fin m → Fin n

namespace Frame

variable {n m : ℕ} (F : Frame n m)

/-- Forces on the members: `(fx, fy)` at the start (opposite at the end), and the moments
at the start and at the end, all acting on the member. -/
structure State (n m : ℕ) where
  /-- Horizontal force at the start. -/
  fx : Fin m → ℚ
  /-- Vertical force at the start. -/
  fy : Fin m → ℚ
  /-- Moment at the start. -/
  ms : Fin m → ℚ
  /-- Moment at the end. -/
  me : Fin m → ℚ
  /-- Horizontal load plus reaction at each node. -/
  px : Fin n → ℚ
  /-- Vertical load plus reaction at each node. -/
  py : Fin n → ℚ
  /-- Moment load plus reaction at each node. -/
  pm : Fin n → ℚ

/-- Horizontal extent of a member. -/
def dx (j : Fin m) : ℚ := F.x (F.stop j) - F.x (F.start j)

/-- Vertical extent of a member. -/
def dy (j : Fin m) : ℚ := F.y (F.stop j) - F.y (F.start j)

/-- Squared length. -/
def lenSq (j : Fin m) : ℚ := F.dx j ^ 2 + F.dy j ^ 2

/-- What the members take at a node: `a` at their start, `b` at their end. -/
def taken (a b : Fin m → ℚ) (i : Fin n) : ℚ :=
  ∑ j, ((if F.start j = i then a j else 0) + if F.stop j = i then b j else 0)

/-- Balance of every member (moments) and every node (forces and moments). -/
structure Equilibrium (s : State n m) : Prop where
  /-- Moments of a member. -/
  member : ∀ j, s.ms j + s.me j = F.dx j * s.fy j - F.dy j * s.fx j
  /-- Horizontal forces at a node. -/
  nodeX : ∀ i, F.taken s.fx (fun j => -s.fx j) i = s.px i
  /-- Vertical forces at a node. -/
  nodeY : ∀ i, F.taken s.fy (fun j => -s.fy j) i = s.py i
  /-- Moments at a node. -/
  nodeM : ∀ i, F.taken s.ms s.me i = s.pm i

/-- The check of equilibrium is exact. -/
instance decidableEquilibrium (s : State n m) : Decidable (F.Equilibrium s) :=
  decidable_of_iff ((∀ j, s.ms j + s.me j = F.dx j * s.fy j - F.dy j * s.fx j) ∧
      (∀ i, F.taken s.fx (fun j => -s.fx j) i = s.px i) ∧
      (∀ i, F.taken s.fy (fun j => -s.fy j) i = s.py i) ∧
      ∀ i, F.taken s.ms s.me i = s.pm i)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

/-- Weighted total of what the members take. -/
theorem sum_mul_taken (c : Fin n → ℚ) (a b : Fin m → ℚ) :
    ∑ i, c i * F.taken a b i = ∑ j, (c (F.start j) * a j + c (F.stop j) * b j) := by
  simp only [taken, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_add, sum_add_distrib]

namespace Equilibrium

variable {F} {s : State n m}

/-- Horizontal loads and reactions balance. -/
theorem force_x (h : F.Equilibrium s) : ∑ i, s.px i = 0 := by
  have := F.sum_mul_taken (fun _ => 1) s.fx (fun j => -s.fx j)
  simpa [h.nodeX] using this

/-- Vertical loads and reactions balance. -/
theorem force_y (h : F.Equilibrium s) : ∑ i, s.py i = 0 := by
  have := F.sum_mul_taken (fun _ => 1) s.fy (fun j => -s.fy j)
  simpa [h.nodeY] using this

/-- **Moments of loads and reactions balance** (about the origin). -/
theorem moment (h : F.Equilibrium s) :
    ∑ i, (s.pm i + (F.x i * s.py i - F.y i * s.px i)) = 0 := by
  have h1 := F.sum_mul_taken (fun _ => 1) s.ms s.me
  have h2 := F.sum_mul_taken F.x s.fy (fun j => -s.fy j)
  have h3 := F.sum_mul_taken F.y s.fx (fun j => -s.fx j)
  simp only [h.nodeM, h.nodeX, h.nodeY, one_mul] at h1 h2 h3
  rw [sum_add_distrib, sum_sub_distrib, h1, h2, h3, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  have := h.member j
  unfold dx dy at this
  linarith

end Equilibrium

/-- Bending moment inside member `j`, at the fraction `t` of its length (balance of the part
before it). -/
noncomputable def innerMoment (s : State n m) (j : Fin m) (t : ℝ) : ℝ :=
  -(s.ms j : ℝ) + t * ((F.dx j * s.fy j - F.dy j * s.fx j : ℚ) : ℝ)

/-- **The largest moment is at an end.** -/
theorem abs_innerMoment_le {s : State n m} (h : F.Equilibrium s) (j : Fin m) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) {b : ℚ} (hs : |s.ms j| ≤ b) (he : |s.me j| ≤ b) :
    |F.innerMoment s j t| ≤ b := by
  have hs' : |(s.ms j : ℝ)| ≤ b := by exact_mod_cast hs
  have he' : |(s.me j : ℝ)| ≤ b := by exact_mod_cast he
  rw [abs_le] at hs' he'
  unfold innerMoment
  rw [← h.member j]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

/-- Axial force of a member (real number; its sign is not needed). -/
noncomputable def axial (s : State n m) (j : Fin m) : ℝ :=
  ((s.fx j * F.dx j + s.fy j * F.dy j : ℚ) : ℝ) / √(F.lenSq j)

/-- Shear force of a member. -/
noncomputable def shear (s : State n m) (j : Fin m) : ℝ :=
  ((F.dx j * s.fy j - F.dy j * s.fx j : ℚ) : ℝ) / √(F.lenSq j)

/-- Strength of each member, and a bound of its axial force. -/
structure Capacity (m : ℕ) where
  /-- Axial strength. -/
  axial : Fin m → ℚ
  /-- Shear strength. -/
  shear : Fin m → ℚ
  /-- Bending strength. -/
  bending : Fin m → ℚ
  /-- Claimed bound of the axial force (checked). -/
  bound : Fin m → ℚ

/-- Exact strength check of one member: axial force and bending together, and shear. -/
def MemberOK (s : State n m) (c : Capacity m) (j : Fin m) : Prop :=
  (0 < F.lenSq j ∧ 0 < c.axial j ∧ 0 ≤ c.shear j ∧ 0 < c.bending j ∧ 0 ≤ c.bound j) ∧
  (s.fx j * F.dx j + s.fy j * F.dy j) ^ 2 ≤ c.bound j ^ 2 * F.lenSq j ∧
  (F.dx j * s.fy j - F.dy j * s.fx j) ^ 2 ≤ c.shear j ^ 2 * F.lenSq j ∧
  c.bound j * c.bending j + |s.ms j| * c.axial j ≤ c.axial j * c.bending j ∧
  c.bound j * c.bending j + |s.me j| * c.axial j ≤ c.axial j * c.bending j

instance decidableMemberOK (s : State n m) (c : Capacity m) (j : Fin m) :
    Decidable (F.MemberOK s c j) := by
  unfold MemberOK; infer_instance

/-- Every member passes. -/
def StrengthOK (s : State n m) (c : Capacity m) : Prop := ∀ j, F.MemberOK s c j

instance decidableStrengthOK (s : State n m) (c : Capacity m) :
    Decidable (F.StrengthOK s c) := by
  unfold StrengthOK; infer_instance

private theorem abs_div_sqrt_le {a b l : ℚ} (hb : 0 ≤ b) (hl : 0 < l) (h : a ^ 2 ≤ b ^ 2 * l) :
    |(a : ℝ) / √(l : ℝ)| ≤ b := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have h' : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * l := by exact_mod_cast h
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hl'), div_le_iff₀ (Real.sqrt_pos.mpr hl')]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hb' (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hl'.le]
  exact h'

/-- **Strength everywhere**: at any point of any member, axial force and bending together
use at most the whole strength, and so does the shear force. -/
theorem strength {s : State n m} {c : Capacity m} (h : F.Equilibrium s) (hc : F.StrengthOK s c)
    (j : Fin m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |F.axial s j| / c.axial j + |F.innerMoment s j t| / c.bending j ≤ 1 ∧
    |F.shear s j| ≤ c.shear j := by
  obtain ⟨⟨hl, ha, hv, hb, hn⟩, e1, e2, e3, e4⟩ := hc j
  have hN := abs_div_sqrt_le hn hl e1
  have ha' : (0 : ℝ) < c.axial j := by exact_mod_cast ha
  have hb' : (0 : ℝ) < c.bending j := by exact_mod_cast hb
  refine ⟨?_, abs_div_sqrt_le hv hl e2⟩
  have hM : |F.innerMoment s j t| ≤ ((max |s.ms j| |s.me j| : ℚ) : ℝ) :=
    F.abs_innerMoment_le h j h0 h1 (le_max_left _ _) (le_max_right _ _)
  have e5 : c.bound j * c.bending j + max |s.ms j| |s.me j| * c.axial j ≤
      c.axial j * c.bending j := by
    rcases max_cases |s.ms j| |s.me j| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  have e5' : (c.bound j : ℝ) * c.bending j + ((max |s.ms j| |s.me j| : ℚ) : ℝ) * c.axial j ≤
      c.axial j * c.bending j := by exact_mod_cast e5
  have hN' : |F.axial s j| ≤ c.bound j := hN
  rw [div_add_div _ _ ha'.ne' hb'.ne', div_le_one (mul_pos ha' hb')]
  have k1 := mul_le_mul_of_nonneg_right hN' hb'.le
  have k2 := mul_le_mul_of_nonneg_right hM ha'.le
  linarith

end Frame

end Englib
