/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tables with linear interpolation

Engineering data often come as tables: a material curve, a steam table, a design chart. A table
is a list of points `(x, y)` with increasing `x`; between two points the value is read on the
straight line through them (linear interpolation).

## Main definitions

* `Table.Sorted pts`: the `x` of the points increase strictly.
* `Table.interp pts t`: the interpolated value at `t`, in any ordered field (below the first point
  the first segment is extended, above the last point the last value is kept).
* `Table.rangeLo pts a b`, `Table.rangeHi pts a b`: the lowest and highest value on `[a, b]`: the
  values at `a` and `b` and at the table points between them.

## Main statements

* `Table.rangeLo_le`, `Table.le_rangeHi`: **for every `t` in `[a, b]`, the interpolated value lies
  between `rangeLo` and `rangeHi`**.
* `Table.continuous_interp`: **the interpolation is continuous**.
* `Table.chord_bounds`: **inside the table, the value rises by between `m` and `M` per unit, when
  every segment slope lies between `m` and `M`**.
* `Table.cast_interp`, `Table.cast_rangeLo`, `Table.cast_rangeHi`: computing with fractions gives
  the same values as in `ℝ`.

## Implementation notes

The ranges are exact: they are reached at `a`, `b` or a table point. Whether the table fits the
data (its points, its spacing) is the user's evidence; a checker refuses inputs outside the
table.

## Tags

table, linear interpolation, piecewise linear, lookup, data
-/

namespace Englib

namespace Table

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The `x` of the points increase strictly. -/
def Sorted (pts : List (ℚ × ℚ)) : Prop := pts.IsChain fun p q => p.1 < q.1

instance (pts : List (ℚ × ℚ)) : Decidable (Sorted pts) := by unfold Sorted; infer_instance

/-- The line through `(x0, y0)` and `(x1, y1)`, at `t`. -/
def seg (x0 y0 x1 y1 : ℚ) (t : F) : F := y0 + (y1 - y0) * (t - x0) / (x1 - x0)

/-- Linear interpolation in the table at `t`. -/
def interp : List (ℚ × ℚ) → F → F
  | [], _ => 0
  | [p], _ => p.2
  | p :: q :: rest, t => if t ≤ q.1 then seg p.1 p.2 q.1 q.2 t else interp (q :: rest) t

/-- Lowest interpolated value on `[a, b]`. -/
def rangeLo : List (ℚ × ℚ) → F → F → F
  | [], _, _ => 0
  | [p], _, _ => p.2
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then min (seg p.1 p.2 q.1 q.2 a) (seg p.1 p.2 q.1 q.2 b)
    else if q.1 ≤ a then rangeLo (q :: rest) a b
    else min (min (seg p.1 p.2 q.1 q.2 a) q.2) (rangeLo (q :: rest) q.1 b)

/-- Highest interpolated value on `[a, b]`. -/
def rangeHi : List (ℚ × ℚ) → F → F → F
  | [], _, _ => 0
  | [p], _, _ => p.2
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then max (seg p.1 p.2 q.1 q.2 a) (seg p.1 p.2 q.1 q.2 b)
    else if q.1 ≤ a then rangeHi (q :: rest) a b
    else max (max (seg p.1 p.2 q.1 q.2 a) q.2) (rangeHi (q :: rest) q.1 b)

lemma seg_right (x0 y0 x1 y1 : ℚ) (h : x0 ≠ x1) : seg x0 y0 x1 y1 (x1 : F) = y1 := by
  have : (x1 : F) - x0 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h))
  simp only [seg]
  rw [mul_div_assoc, div_self this, mul_one]
  ring

/-- At its first point, a sorted table gives its first value. -/
lemma interp_head (p : ℚ × ℚ) (rest : List (ℚ × ℚ)) (h : Sorted (p :: rest)) :
    interp (p :: rest) (p.1 : F) = p.2 := by
  match rest, h with
  | [], _ => rfl
  | q :: rest, h =>
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 h).1
    have hle : (p.1 : F) ≤ q.1 := by exact_mod_cast hpq.le
    simp [interp, hle, seg]

/-- A line on `[a, b]` lies between its values at `a` and `b`. -/
lemma seg_between (x0 y0 x1 y1 : ℚ) (h : x0 < x1) {a b t : F} (ha : a ≤ t) (hb : t ≤ b) :
    min (seg x0 y0 x1 y1 a) (seg x0 y0 x1 y1 b) ≤ seg x0 y0 x1 y1 t ∧
      seg x0 y0 x1 y1 t ≤ max (seg x0 y0 x1 y1 a) (seg x0 y0 x1 y1 b) := by
  have hd : (0 : F) < x1 - x0 := sub_pos.2 (by exact_mod_cast h)
  have e : ∀ s : F, seg x0 y0 x1 y1 s = y0 + ((y1 - y0) / (x1 - x0)) * (s - x0) := by
    intro s; simp only [seg]; ring
  rw [e, e, e]
  rcases le_total 0 (((y1 : F) - y0) / (x1 - x0)) with hm | hm
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- **For every `t` in `[a, b]`, the interpolated value lies between `rangeLo` and `rangeHi`.** -/
theorem mem_range : ∀ (pts : List (ℚ × ℚ)), Sorted pts → ∀ {a b t : F}, a ≤ t → t ≤ b →
    rangeLo pts a b ≤ interp pts t ∧ interp pts t ≤ rangeHi pts a b
  | [], _, _, _, _, _, _ => by simp [rangeLo, rangeHi, interp]
  | [p], _, _, _, _, _, _ => by simp [rangeLo, rangeHi, interp]
  | p :: q :: rest, hs, a, b, t, ha, hb => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hne : p.1 ≠ q.1 := hpq.ne
    have hq := interp_head (F := F) q rest hs'
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s → interp (p :: q :: rest) s = interp (q :: rest) s := by
      intro s hs
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs
        rw [this, seg_right _ _ _ _ hne, hq]
      · rfl
    simp only [rangeLo, rangeHi]
    split_ifs with h1 h2
    · have ht : t ≤ q.1 := hb.trans h1
      simp only [interp, ht, ↓reduceIte]
      exact seg_between _ _ _ _ hpq ha hb
    · rw [tail_eq t (h2.trans ha)]
      exact mem_range (q :: rest) hs' ha hb
    · rw [not_le] at h1 h2
      rcases le_total t q.1 with ht | ht
      · simp only [interp, ht, ↓reduceIte]
        have := seg_between p.1 p.2 q.1 q.2 hpq ha ht
        rw [seg_right _ _ _ _ hne] at this
        exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
      · rw [tail_eq t ht]
        have hr := mem_range (q :: rest) hs' (a := (q.1 : F)) (b := b) ht hb
        exact ⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩

/-- Lower end of `mem_range`. -/
theorem rangeLo_le {pts : List (ℚ × ℚ)} (hs : Sorted pts) {a b t : F} (ha : a ≤ t) (hb : t ≤ b) :
    rangeLo pts a b ≤ interp pts t := (mem_range pts hs ha hb).1

/-- Upper end of `mem_range`. -/
theorem le_rangeHi {pts : List (ℚ × ℚ)} (hs : Sorted pts) {a b t : F} (ha : a ≤ t) (hb : t ≤ b) :
    interp pts t ≤ rangeHi pts a b := (mem_range pts hs ha hb).2

/-- The table covers `[a, b]`: its first `x` is at most `a`, its last `x` at least `b`. -/
def covers (pts : List (ℚ × ℚ)) (a b : ℚ) : Bool :=
  match pts.head?, pts.getLast? with
  | some p, some q => decide (p.1 ≤ a ∧ b ≤ q.1)
  | _, _ => false

/-- Slope of the segment from `p` to `q`. -/
def sl (p q : ℚ × ℚ) : ℚ := (q.2 - p.2) / (q.1 - p.1)

/-- Every segment slope lies between `m` and `M`. -/
def SlopesIn (m M : ℚ) (pts : List (ℚ × ℚ)) : Prop :=
  pts.IsChain fun p q => m ≤ sl p q ∧ sl p q ≤ M

instance (m M : ℚ) (pts : List (ℚ × ℚ)) : Decidable (SlopesIn m M pts) := by
  unfold SlopesIn; infer_instance

/-- On one segment the value changes by the segment slope times the change of `t`. -/
lemma seg_sub (x0 y0 x1 y1 : ℚ) (u v : F) :
    seg x0 y0 x1 y1 v - seg x0 y0 x1 y1 u = (sl (x0, y0) (x1, y1) : F) * (v - u) := by
  simp only [seg, sl]
  push_cast
  ring

/-- **Inside the table, the value rises by between `m` and `M` per unit**, when every segment
slope lies between `m` and `M`. -/
theorem chord_bounds {m M : ℚ} : ∀ (pts : List (ℚ × ℚ)), Sorted pts → SlopesIn m M pts →
    ∀ {u v : F}, (∀ p ∈ pts.head?, (p.1 : F) ≤ u) → (∀ q ∈ pts.getLast?, v ≤ q.1) →
      pts ≠ [] → u ≤ v →
      (m : F) * (v - u) ≤ interp pts v - interp pts u ∧
        interp pts v - interp pts u ≤ (M : F) * (v - u)
  | [], _, _, _, _, _, _, h, _ => absurd rfl h
  | [p], _, _, u, v, hu, hv, _, huv => by
    have h1 : (p.1 : F) ≤ u := hu p rfl
    have h2 : v ≤ p.1 := hv p rfl
    have : v - u = 0 := by linarith
    simp [interp, this]
  | p :: q :: rest, hs, hm, u, v, hu, hv, _, huv => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hm0 := (List.isChain_cons_cons.1 hm).1
    have hm' : SlopesIn m M (q :: rest) := (List.isChain_cons_cons.1 hm).2
    have hne : p.1 ≠ q.1 := hpq.ne
    have hq := interp_head (F := F) q rest hs'
    have hv' : ∀ r ∈ (q :: rest).getLast?, v ≤ r.1 := by
      intro r hr
      exact hv r (by rw [List.getLast?_cons_cons]; exact hr)
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s → interp (p :: q :: rest) s = interp (q :: rest) s := by
      intro s hs
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs
        rw [this, seg_right _ _ _ _ hne, hq]
      · rfl
    have seg_case : ∀ {a b : F}, a ≤ b → b ≤ q.1 →
        (m : F) * (b - a) ≤ interp (p :: q :: rest) b - interp (p :: q :: rest) a ∧
          interp (p :: q :: rest) b - interp (p :: q :: rest) a ≤ (M : F) * (b - a) := by
      intro a b hab hb
      have ha : a ≤ q.1 := hab.trans hb
      simp only [interp, ha, hb, ↓reduceIte]
      rw [seg_sub]
      have e1 : (m : F) ≤ sl (p.1, p.2) (q.1, q.2) := by exact_mod_cast hm0.1
      have e2 : (sl (p.1, p.2) (q.1, q.2) : F) ≤ M := by exact_mod_cast hm0.2
      have hd : (0 : F) ≤ b - a := sub_nonneg.2 hab
      exact ⟨mul_le_mul_of_nonneg_right e1 hd, mul_le_mul_of_nonneg_right e2 hd⟩
    by_cases h1 : v ≤ q.1
    · exact seg_case huv h1
    · rw [not_le] at h1
      by_cases h2 : (q.1 : F) ≤ u
      · rw [tail_eq v (h2.trans huv), tail_eq u h2]
        exact chord_bounds (q :: rest) hs' hm' (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]; exact h2) hv' (List.cons_ne_nil _ _) huv
      · rw [not_le] at h2
        have A := seg_case h2.le le_rfl
        have B := chord_bounds (q :: rest) hs' hm' (u := (q.1 : F)) (v := v) (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]) hv' (List.cons_ne_nil _ _) h1.le
        rw [← tail_eq v h1.le, ← tail_eq (q.1 : F) le_rfl] at B
        constructor
        · nlinarith [A.1, B.1]
        · nlinarith [A.2, B.2]

/-- **The interpolation is continuous** (for a sorted table, in `ℝ`). -/
theorem continuous_interp : ∀ (pts : List (ℚ × ℚ)), Sorted pts →
    Continuous fun t : ℝ => interp pts t
  | [], _ => continuous_const
  | [p], _ => continuous_const
  | p :: q :: rest, hs => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hne : p.1 ≠ q.1 := hpq.ne
    simp only [interp]
    refine Continuous.if_le ?_ (continuous_interp (q :: rest) hs') continuous_id
      continuous_const ?_
    · change Continuous fun t : ℝ => (p.2 : ℝ) + ((q.2 : ℝ) - p.2) * (t - p.1) / ((q.1 : ℝ) - p.1)
      fun_prop
    · intro t ht
      rw [ht, seg_right _ _ _ _ hne, interp_head q rest hs']

/-- Computing with fractions gives the same value as in `ℝ`. -/
theorem cast_interp : ∀ (pts : List (ℚ × ℚ)) (t : ℚ), ((interp pts t : ℚ) : ℝ) = interp pts (t : ℝ)
  | [], _ => by simp [interp]
  | [p], _ => by simp [interp]
  | p :: q :: rest, t => by
    simp only [interp, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp [seg]
    · exact cast_interp (q :: rest) t

/-- Computing with fractions gives the same lowest value as in `ℝ`. -/
theorem cast_rangeLo : ∀ (pts : List (ℚ × ℚ)) (a b : ℚ),
    ((rangeLo pts a b : ℚ) : ℝ) = rangeLo pts (a : ℝ) (b : ℝ)
  | [], _, _ => by simp [rangeLo]
  | [p], _, _ => by simp [rangeLo]
  | p :: q :: rest, a, b => by
    simp only [rangeLo, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp [seg]
    · exact cast_rangeLo (q :: rest) a b
    · rw [Rat.cast_min, Rat.cast_min, cast_rangeLo (q :: rest) q.1 b]
      simp [seg]

/-- Computing with fractions gives the same highest value as in `ℝ`. -/
theorem cast_rangeHi : ∀ (pts : List (ℚ × ℚ)) (a b : ℚ),
    ((rangeHi pts a b : ℚ) : ℝ) = rangeHi pts (a : ℝ) (b : ℝ)
  | [], _, _ => by simp [rangeHi]
  | [p], _, _ => by simp [rangeHi]
  | p :: q :: rest, a, b => by
    simp only [rangeHi, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp [seg]
    · exact cast_rangeHi (q :: rest) a b
    · rw [Rat.cast_max, Rat.cast_max, cast_rangeHi (q :: rest) q.1 b]
      simp [seg]

end Table

end Englib
