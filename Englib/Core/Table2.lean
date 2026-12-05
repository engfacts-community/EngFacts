/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Table
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Constructions

/-!
# Tables of two inputs

Many engineering charts have two inputs: a fan curve for several speeds, a steam property in
pressure and temperature, a lift coefficient in Mach number and angle. Such a table is a list of
*rows*. Each row sits at one value `y` of the second input and is an ordinary table (`Table`)
along the first input `x`. Between two rows the value is read on the straight line between them
(bilinear interpolation on a grid; here the rows may even have different `x` points).

## Main definitions

* `Table2.Sorted rows`: the `y` of the rows increase strictly and every row is sorted.
* `Table2.interp rows x y`: the value at `(x, y)` (above the last row the last row is kept).
* `Table2.rangeLo rows xa xb a b`, `Table2.rangeHi rows xa xb a b`: a lowest and a highest value
  on `[xa, xb] × [a, b]`: the ranges of the rows that a point of `[a, b]` can use.

## Main statements

* `Table2.mem_range`: **for `x` in `[xa, xb]` and `y` in `[a, b]`, the value lies between
  `rangeLo` and `rangeHi`**, when the first row is at or below `a`.
* `Table2.continuous_interp`: **the value is continuous in both inputs**.
* `Table2.cast_rangeLo`, `Table2.cast_rangeHi`: computing with fractions gives the same bounds as
  in `ℝ`.

## Implementation notes

Between two rows the value is a weighted mean of the two rows, so it lies within their ranges.
The bounds are not always the exact lowest and highest values, but they are safe. A checker
refuses points outside the table (`covers`).

## Tags

table, bilinear interpolation, grid, chart, lookup, data
-/

namespace Englib

namespace Table2

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A table of two inputs: rows `(y, points along x)`. -/
abbrev Rows := List (ℚ × List (ℚ × ℚ))

/-- The `y` of the rows increase strictly, and every row is a sorted table. -/
def Sorted (rows : Rows) : Prop :=
  rows.IsChain (fun p q => p.1 < q.1) ∧ ∀ r ∈ rows, Table.Sorted r.2

instance (rows : Rows) : Decidable (Sorted rows) := by unfold Sorted; infer_instance

/-- The straight line from `u` at `y0` to `v` at `y1`, at `t`. -/
def blend (u v : F) (y0 y1 : ℚ) (t : F) : F := u + (v - u) * (t - y0) / (y1 - y0)

/-- The value at `(x, y)`: each row read at `x`, then a straight line between two rows. -/
def interp : Rows → F → F → F
  | [], _, _ => 0
  | [p], x, _ => Table.interp p.2 x
  | p :: q :: rest, x, y =>
    if y ≤ q.1 then blend (Table.interp p.2 x) (Table.interp q.2 x) p.1 q.1 y
    else interp (q :: rest) x y

/-- A lowest value on `[xa, xb] × [a, b]`. -/
def rangeLo : Rows → F → F → F → F → F
  | [], _, _, _, _ => 0
  | [p], xa, xb, _, _ => Table.rangeLo p.2 xa xb
  | p :: q :: rest, xa, xb, a, b =>
    if b ≤ q.1 then min (Table.rangeLo p.2 xa xb) (Table.rangeLo q.2 xa xb)
    else if q.1 ≤ a then rangeLo (q :: rest) xa xb a b
    else min (Table.rangeLo p.2 xa xb) (rangeLo (q :: rest) xa xb q.1 b)

/-- A highest value on `[xa, xb] × [a, b]`. -/
def rangeHi : Rows → F → F → F → F → F
  | [], _, _, _, _ => 0
  | [p], xa, xb, _, _ => Table.rangeHi p.2 xa xb
  | p :: q :: rest, xa, xb, a, b =>
    if b ≤ q.1 then max (Table.rangeHi p.2 xa xb) (Table.rangeHi q.2 xa xb)
    else if q.1 ≤ a then rangeHi (q :: rest) xa xb a b
    else max (Table.rangeHi p.2 xa xb) (rangeHi (q :: rest) xa xb q.1 b)

/-- The table covers `[xa, xb] × [a, b]`: the rows cover `[a, b]` and every row covers
`[xa, xb]`. -/
def covers (rows : Rows) (xa xb a b : ℚ) : Bool :=
  Table.covers (rows.map fun r => (r.1, 0)) a b && rows.all fun r => Table.covers r.2 xa xb

lemma blend_right (u v : F) (y0 y1 : ℚ) (h : y0 ≠ y1) : blend u v y0 y1 (y1 : F) = v := by
  have : (y1 : F) - y0 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h))
  simp only [blend]
  rw [mul_div_assoc, div_self this, mul_one]
  ring

/-- Between the two rows, the line is a weighted mean: it stays between bounds of both. -/
lemma blend_between {u v L H : F} {y0 y1 : ℚ} (h : y0 < y1) {t : F} (h0 : (y0 : F) ≤ t)
    (h1 : t ≤ y1) (hu : L ≤ u ∧ u ≤ H) (hv : L ≤ v ∧ v ≤ H) :
    L ≤ blend u v y0 y1 t ∧ blend u v y0 y1 t ≤ H := by
  have hd : (0 : F) < y1 - y0 := sub_pos.2 (by exact_mod_cast h)
  set s := (t - y0) / ((y1 : F) - y0) with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) hd.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith
  have e : blend u v y0 y1 t = (1 - s) * u + s * v := by
    simp only [blend, hs]; field_simp; ring
  rw [e]
  constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]

/-- At its first row, a table gives that row. -/
lemma interp_head (p : ℚ × List (ℚ × ℚ)) (rest : Rows)
    (h : (p :: rest).IsChain (fun p q => p.1 < q.1)) (x : F) :
    interp (p :: rest) x (p.1 : F) = Table.interp p.2 x := by
  match rest, h with
  | [], _ => rfl
  | q :: rest, h =>
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 h).1
    have hle : (p.1 : F) ≤ q.1 := by exact_mod_cast hpq.le
    simp [interp, hle, blend]

/-- **For `x` in `[xa, xb]` and `y` in `[a, b]` (the first row at or below `a`), the value lies
between `rangeLo` and `rangeHi`.** -/
theorem mem_range : ∀ (rows : Rows), Sorted rows → ∀ {xa xb x a b y : F}, xa ≤ x → x ≤ xb →
    (∀ r ∈ rows.head?, (r.1 : F) ≤ a) → a ≤ y → y ≤ b →
    rangeLo rows xa xb a b ≤ interp rows x y ∧ interp rows x y ≤ rangeHi rows xa xb a b
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by simp [rangeLo, rangeHi, interp]
  | [p], hs, _, _, _, _, _, _, hxa, hxb, _, _, _ => by
    simp only [rangeLo, rangeHi, interp]
    exact Table.mem_range p.2 (hs.2 p (by simp)) hxa hxb
  | p :: q :: rest, hs, xa, xb, x, a, b, y, hxa, hxb, hfirst, ha, hb => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs.1).1
    have hs' : Sorted (q :: rest) :=
      ⟨(List.isChain_cons_cons.1 hs.1).2, fun r hr => hs.2 r (List.mem_cons_of_mem _ hr)⟩
    have hne : p.1 ≠ q.1 := hpq.ne
    have hp := Table.mem_range p.2 (hs.2 p (by simp)) hxa hxb
    have hq := Table.mem_range q.2 (hs.2 q (by simp)) hxa hxb
    have hpa : (p.1 : F) ≤ a := hfirst p (by simp)
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s →
        interp (p :: q :: rest) x s = interp (q :: rest) x s := by
      intro s hs1
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs1
        rw [this, blend_right _ _ _ _ hne, interp_head q rest hs'.1]
      · rfl
    simp only [rangeLo, rangeHi]
    split_ifs with h1 h2
    · have hy : y ≤ q.1 := hb.trans h1
      simp only [interp, hy, ↓reduceIte]
      exact blend_between hpq (hpa.trans ha) hy
        ⟨min_le_left _ _ |>.trans hp.1, hp.2.trans (le_max_left _ _)⟩
        ⟨min_le_right _ _ |>.trans hq.1, hq.2.trans (le_max_right _ _)⟩
    · rw [tail_eq y (h2.trans ha)]
      exact mem_range (q :: rest) hs' hxa hxb (fun r hr => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr; rw [← hr]; exact h2)
        ha hb
    · rw [not_le] at h1 h2
      have hr : ∀ y' : F, (q.1 : F) ≤ y' → y' ≤ b →
          rangeLo (q :: rest) xa xb (q.1 : F) b ≤ interp (q :: rest) x y' ∧
            interp (q :: rest) x y' ≤ rangeHi (q :: rest) xa xb (q.1 : F) b :=
        fun y' hy hyb => mem_range (q :: rest) hs' hxa hxb (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr; rw [← hr]) hy hyb
      have hq2 := hr q.1 le_rfl h1.le
      rw [interp_head q rest hs'.1] at hq2
      rcases le_total y q.1 with hy | hy
      · simp only [interp, hy, ↓reduceIte]
        exact blend_between hpq (hpa.trans ha) hy
          ⟨min_le_left _ _ |>.trans hp.1, hp.2.trans (le_max_left _ _)⟩
          ⟨min_le_right _ _ |>.trans hq2.1, hq2.2.trans (le_max_right _ _)⟩
      · rw [tail_eq y hy]
        have := hr y hy hb
        exact ⟨(min_le_right _ _).trans this.1, this.2.trans (le_max_right _ _)⟩

/-- **The value is continuous in both inputs** (for a sorted table, in `ℝ`). -/
theorem continuous_interp : ∀ (rows : Rows), Sorted rows →
    Continuous fun z : ℝ × ℝ => interp rows z.1 z.2
  | [], _ => continuous_const
  | [p], hs => (Table.continuous_interp p.2 (hs.2 p (by simp))).comp
      (continuous_fst (X := ℝ) (Y := ℝ))
  | p :: q :: rest, hs => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs.1).1
    have hs' : Sorted (q :: rest) :=
      ⟨(List.isChain_cons_cons.1 hs.1).2, fun r hr => hs.2 r (List.mem_cons_of_mem _ hr)⟩
    have hne : p.1 ≠ q.1 := hpq.ne
    have cp := (Table.continuous_interp p.2 (hs.2 p (by simp))).comp
      (continuous_fst (X := ℝ) (Y := ℝ))
    have cq := (Table.continuous_interp q.2 (hs.2 q (by simp))).comp
      (continuous_fst (X := ℝ) (Y := ℝ))
    simp only [interp]
    refine Continuous.if_le ?_ (continuous_interp (q :: rest) hs') continuous_snd
      continuous_const ?_
    · simp only [blend]
      exact cp.add ((cq.sub cp).mul (continuous_snd.sub continuous_const) |>.div_const _)
    · intro z hz
      rw [hz, blend_right _ _ _ _ hne, interp_head q rest hs'.1]

/-- Computing with fractions gives the same lowest value as in `ℝ`. -/
theorem cast_rangeLo : ∀ (rows : Rows) (xa xb a b : ℚ),
    ((rangeLo rows xa xb a b : ℚ) : ℝ) = rangeLo rows (xa : ℝ) xb a b
  | [], _, _, _, _ => by simp [rangeLo]
  | [p], xa, xb, _, _ => by simp [rangeLo, Table.cast_rangeLo]
  | p :: q :: rest, xa, xb, a, b => by
    simp only [rangeLo, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp [Table.cast_rangeLo]
    · exact cast_rangeLo (q :: rest) xa xb a b
    · rw [Rat.cast_min, cast_rangeLo (q :: rest) xa xb q.1 b, Table.cast_rangeLo]

/-- Computing with fractions gives the same highest value as in `ℝ`. -/
theorem cast_rangeHi : ∀ (rows : Rows) (xa xb a b : ℚ),
    ((rangeHi rows xa xb a b : ℚ) : ℝ) = rangeHi rows (xa : ℝ) xb a b
  | [], _, _, _, _ => by simp [rangeHi]
  | [p], xa, xb, _, _ => by simp [rangeHi, Table.cast_rangeHi]
  | p :: q :: rest, xa, xb, a, b => by
    simp only [rangeHi, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp [Table.cast_rangeHi]
    · exact cast_rangeHi (q :: rest) xa xb a b
    · rw [Rat.cast_max, cast_rangeHi (q :: rest) xa xb q.1 b, Table.cast_rangeHi]

/-- When the table covers `[xa, xb] × [a, b]`, its first row is at or below `a`. -/
lemma first_le {rows : Rows} {xa xb a b : ℚ} (h : covers rows xa xb a b = true) :
    ∀ r ∈ rows.head?, (r.1 : ℚ) ≤ a := by
  intro r hr
  simp only [covers, Bool.and_eq_true, Table.covers] at h
  obtain ⟨h1, -⟩ := h
  match rows, hr with
  | p :: rest, hr =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
    subst hr
    simp only [List.map_cons, List.head?_cons] at h1
    split at h1
    · rename_i p' q' e1 e2
      simp only [Option.some.injEq] at e1
      subst e1
      exact (of_decide_eq_true h1).1
    · simp at h1

end Table2

end Englib
