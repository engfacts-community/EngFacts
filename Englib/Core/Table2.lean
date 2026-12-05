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
  on `[xa, xb] × [a, b]`: between two rows, the line between the rows' lowest (or highest) values,
  read at `a` and `b`, so the bounds tighten as `[a, b]` shrinks.

## Main statements

* `Table2.mem_range`: **for `x` in `[xa, xb]` and `y` in `[a, b]`, the value lies between
  `rangeLo` and `rangeHi`**, when the first row is at or below `a`.
* `Table2.continuous_interp`: **the value is continuous in both inputs**.
* `Table2.cast_rangeLo`, `Table2.cast_rangeHi`: computing with fractions gives the same bounds as
  in `ℝ`.

## Implementation notes

Between two rows the value is a weighted mean of the two rows, so it lies between the same
weighted mean of their lowest values and of their highest values.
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

/-- A lowest value on `[xa, xb] × [a, b]`: between two rows, the line between their lowest values,
read at `a` and at `b`. -/
def rangeLo : Rows → F → F → F → F → F
  | [], _, _, _, _ => 0
  | [p], xa, xb, _, _ => Table.rangeLo p.2 xa xb
  | p :: q :: rest, xa, xb, a, b =>
    let lp := Table.rangeLo p.2 xa xb
    let lq := Table.rangeLo q.2 xa xb
    if b ≤ q.1 then min (blend lp lq p.1 q.1 a) (blend lp lq p.1 q.1 b)
    else if q.1 ≤ a then rangeLo (q :: rest) xa xb a b
    else min (min (blend lp lq p.1 q.1 a) lq) (rangeLo (q :: rest) xa xb q.1 b)

/-- A highest value on `[xa, xb] × [a, b]`: between two rows, the line between their highest
values, read at `a` and at `b`. -/
def rangeHi : Rows → F → F → F → F → F
  | [], _, _, _, _ => 0
  | [p], xa, xb, _, _ => Table.rangeHi p.2 xa xb
  | p :: q :: rest, xa, xb, a, b =>
    let hp := Table.rangeHi p.2 xa xb
    let hq := Table.rangeHi q.2 xa xb
    if b ≤ q.1 then max (blend hp hq p.1 q.1 a) (blend hp hq p.1 q.1 b)
    else if q.1 ≤ a then rangeHi (q :: rest) xa xb a b
    else max (max (blend hp hq p.1 q.1 a) hq) (rangeHi (q :: rest) xa xb q.1 b)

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

/-- Between the two rows, the value is at least the line between lower bounds of the rows (and at
most the line between upper bounds). -/
lemma blend_mono {u v L L' : F} {y0 y1 : ℚ} (h : y0 < y1) {t : F} (h0 : (y0 : F) ≤ t)
    (h1 : t ≤ y1) (hu : L ≤ u) (hv : L' ≤ v) : blend L L' y0 y1 t ≤ blend u v y0 y1 t := by
  have hd : (0 : F) < y1 - y0 := sub_pos.2 (by exact_mod_cast h)
  set s := (t - y0) / ((y1 : F) - y0) with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) hd.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one hd]; linarith
  have e : ∀ a b : F, blend a b y0 y1 t = (1 - s) * a + s * b := by
    intro a b; simp only [blend, hs]; field_simp; ring
  rw [e, e]
  nlinarith

/-- A line on `[a, b]` lies between its values at `a` and `b`. -/
lemma blend_ends (u v : F) {y0 y1 : ℚ} (h : y0 < y1) {a b t : F} (ha : a ≤ t) (hb : t ≤ b) :
    min (blend u v y0 y1 a) (blend u v y0 y1 b) ≤ blend u v y0 y1 t ∧
      blend u v y0 y1 t ≤ max (blend u v y0 y1 a) (blend u v y0 y1 b) := by
  have hd : (0 : F) < y1 - y0 := sub_pos.2 (by exact_mod_cast h)
  have e : ∀ r : F, blend u v y0 y1 r = u + ((v - u) / (y1 - y0)) * (r - y0) := by
    intro r; simp only [blend]; ring
  rw [e, e, e]
  rcases le_total 0 ((v - u) / ((y1 : F) - y0)) with hm | hm
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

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
    -- On the segment from `p` to `q`, at `y` between `a'` and `b'`.
    have seg : ∀ {a' b' : F}, (p.1 : F) ≤ a' → a' ≤ y → y ≤ b' → y ≤ q.1 →
        min (blend (Table.rangeLo p.2 xa xb) (Table.rangeLo q.2 xa xb) p.1 q.1 a')
            (blend (Table.rangeLo p.2 xa xb) (Table.rangeLo q.2 xa xb) p.1 q.1 b') ≤
          interp (p :: q :: rest) x y ∧
        interp (p :: q :: rest) x y ≤
          max (blend (Table.rangeHi p.2 xa xb) (Table.rangeHi q.2 xa xb) p.1 q.1 a')
            (blend (Table.rangeHi p.2 xa xb) (Table.rangeHi q.2 xa xb) p.1 q.1 b') := by
      intro a' b' hpa' ha' hb' hyq
      simp only [interp, hyq, ↓reduceIte]
      have h0 : (p.1 : F) ≤ y := hpa'.trans ha'
      constructor
      · exact (blend_ends _ _ hpq ha' hb').1.trans (blend_mono hpq h0 hyq hp.1 hq.1)
      · exact (blend_mono hpq h0 hyq hp.2 hq.2).trans (blend_ends _ _ hpq ha' hb').2
    simp only [rangeLo, rangeHi]
    split_ifs with h1 h2
    · exact seg hpa ha hb (hb.trans h1)
    · rw [tail_eq y (h2.trans ha)]
      exact mem_range (q :: rest) hs' hxa hxb (fun r hr => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr; rw [← hr]; exact h2)
        ha hb
    · rw [not_le] at h1 h2
      rcases le_total y q.1 with hy | hy
      · have := seg hpa ha hy hy
        rw [blend_right _ _ _ _ hne, blend_right _ _ _ _ hne] at this
        exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
      · rw [tail_eq y hy]
        have := mem_range (q :: rest) hs' (a := (q.1 : F)) (b := b) hxa hxb (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr; rw [← hr]) hy hb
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
    · simp [Table.cast_rangeLo, blend]
    · exact cast_rangeLo (q :: rest) xa xb a b
    · rw [Rat.cast_min, Rat.cast_min, cast_rangeLo (q :: rest) xa xb q.1 b]
      simp [Table.cast_rangeLo, blend]

/-- Computing with fractions gives the same highest value as in `ℝ`. -/
theorem cast_rangeHi : ∀ (rows : Rows) (xa xb a b : ℚ),
    ((rangeHi rows xa xb a b : ℚ) : ℝ) = rangeHi rows (xa : ℝ) xb a b
  | [], _, _, _, _ => by simp [rangeHi]
  | [p], xa, xb, _, _ => by simp [rangeHi, Table.cast_rangeHi]
  | p :: q :: rest, xa, xb, a, b => by
    simp only [rangeHi, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp [Table.cast_rangeHi, blend]
    · exact cast_rangeHi (q :: rest) xa xb a b
    · rw [Rat.cast_max, Rat.cast_max, cast_rangeHi (q :: rest) xa xb q.1 b]
      simp [Table.cast_rangeHi, blend]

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

/-! ### Slopes -/

/-- The value at `y` when row `r` gives the value `g r` (the rows joined by straight lines). -/
def interpG (g : List (ℚ × ℚ) → F) : Rows → F → F
  | [], _ => 0
  | [p], _ => g p.2
  | p :: q :: rest, y =>
    if y ≤ q.1 then blend (g p.2) (g q.2) p.1 q.1 y else interpG g (q :: rest) y

omit [IsStrictOrderedRing F] in
lemma interp_eq (x : F) : ∀ (rows : Rows) (y : F),
    interp rows x y = interpG (fun r => Table.interp r x) rows y
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: rest, y => by
    simp only [interp, interpG]
    split_ifs
    · rfl
    · exact interp_eq x (q :: rest) y

/-- Joining rows by straight lines commutes with differences and divisions. -/
lemma interpG_sub_div (g g' : List (ℚ × ℚ) → F) (c : F) : ∀ (rows : Rows) (y : F),
    interpG (fun r => (g r - g' r) / c) rows y = (interpG g rows y - interpG g' rows y) / c
  | [], _ => by simp [interpG]
  | [_], _ => rfl
  | p :: q :: rest, y => by
    simp only [interpG]
    split_ifs
    · simp only [blend]; ring
    · exact interpG_sub_div g g' c (q :: rest) y

/-- At or above the first row, the value is a weighted mean of rows: it stays between bounds that
hold for every row. -/
lemma interpG_between {g : List (ℚ × ℚ) → F} {L H : F} : ∀ (rows : Rows),
    rows.IsChain (fun p q => p.1 < q.1) → rows ≠ [] →
    (∀ r ∈ rows, L ≤ g r.2 ∧ g r.2 ≤ H) → ∀ {y : F}, (∀ r ∈ rows.head?, (r.1 : F) ≤ y) →
      L ≤ interpG g rows y ∧ interpG g rows y ≤ H
  | [], _, h, _, _, _ => absurd rfl h
  | [p], _, _, hg, _, _ => hg p (by simp)
  | p :: q :: rest, hs, _, hg, y, hy => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    simp only [interpG]
    split_ifs with h
    · exact blend_between hpq (hy p (by simp)) h (hg p (by simp)) (hg q (by simp))
    · exact interpG_between (q :: rest) (List.isChain_cons_cons.1 hs).2 (List.cons_ne_nil _ _)
        (fun r hr => hg r (List.mem_cons_of_mem _ hr)) (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]; exact (not_le.1 h).le)

lemma interpG_head (g : List (ℚ × ℚ) → F) (p : ℚ × List (ℚ × ℚ)) (rest : Rows)
    (h : (p :: rest).IsChain (fun p q => p.1 < q.1)) :
    interpG g (p :: rest) (p.1 : F) = g p.2 := by
  match rest, h with
  | [], _ => rfl
  | q :: rest, h =>
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 h).1
    have hle : (p.1 : F) ≤ q.1 := by exact_mod_cast hpq.le
    simp [interpG, hle, blend]

/-- **Between the first and the last row, the value rises by between `m` and `M` per unit of
`y`**, when it rises by that much between any two neighbouring rows. -/
theorem chordG {g : List (ℚ × ℚ) → F} {m M : F} : ∀ (rows : Rows),
    rows.IsChain (fun p q => p.1 < q.1) →
    rows.IsChain (fun p q => m * ((q.1 : F) - p.1) ≤ g q.2 - g p.2 ∧
      g q.2 - g p.2 ≤ M * ((q.1 : F) - p.1)) →
    ∀ {u v : F}, (∀ p ∈ rows.head?, (p.1 : F) ≤ u) → (∀ q ∈ rows.getLast?, v ≤ q.1) →
      rows ≠ [] → u ≤ v →
      m * (v - u) ≤ interpG g rows v - interpG g rows u ∧
        interpG g rows v - interpG g rows u ≤ M * (v - u)
  | [], _, _, _, _, _, _, h, _ => absurd rfl h
  | [p], _, _, u, v, hu, hv, _, huv => by
    have h1 : (p.1 : F) ≤ u := hu p rfl
    have h2 : v ≤ p.1 := hv p rfl
    have : v - u = 0 := by linarith
    simp [interpG, this]
  | p :: q :: rest, hs, hm, u, v, hu, hv, _, huv => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' := (List.isChain_cons_cons.1 hs).2
    have hm0 := (List.isChain_cons_cons.1 hm).1
    have hm' := (List.isChain_cons_cons.1 hm).2
    have hne : p.1 ≠ q.1 := hpq.ne
    have hd : (0 : F) < q.1 - p.1 := sub_pos.2 (by exact_mod_cast hpq)
    have hq := interpG_head g q rest hs'
    have hv' : ∀ r ∈ (q :: rest).getLast?, v ≤ r.1 := by
      intro r hr
      exact hv r (by rw [List.getLast?_cons_cons]; exact hr)
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s →
        interpG g (p :: q :: rest) s = interpG g (q :: rest) s := by
      intro s hs1
      simp only [interpG]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs1
        rw [this, blend_right _ _ _ _ hne, hq]
      · rfl
    have seg_case : ∀ {a b : F}, a ≤ b → b ≤ q.1 →
        m * (b - a) ≤ interpG g (p :: q :: rest) b - interpG g (p :: q :: rest) a ∧
          interpG g (p :: q :: rest) b - interpG g (p :: q :: rest) a ≤ M * (b - a) := by
      intro a b hab hb
      have ha : a ≤ q.1 := hab.trans hb
      simp only [interpG, ha, hb, ↓reduceIte]
      have e : blend (g p.2) (g q.2) p.1 q.1 b - blend (g p.2) (g q.2) p.1 q.1 a =
          (g q.2 - g p.2) / ((q.1 : F) - p.1) * (b - a) := by
        simp only [blend]; ring
      rw [e]
      have hdba : (0 : F) ≤ b - a := sub_nonneg.2 hab
      have e1 : m ≤ (g q.2 - g p.2) / ((q.1 : F) - p.1) := by rw [le_div_iff₀ hd]; exact hm0.1
      have e2 : (g q.2 - g p.2) / ((q.1 : F) - p.1) ≤ M := by rw [div_le_iff₀ hd]; exact hm0.2
      exact ⟨mul_le_mul_of_nonneg_right e1 hdba, mul_le_mul_of_nonneg_right e2 hdba⟩
    by_cases h1 : v ≤ q.1
    · exact seg_case huv h1
    · rw [not_le] at h1
      by_cases h2 : (q.1 : F) ≤ u
      · rw [tail_eq v (h2.trans huv), tail_eq u h2]
        exact chordG (q :: rest) hs' hm' (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]; exact h2) hv' (List.cons_ne_nil _ _) huv
      · rw [not_le] at h2
        have A := seg_case h2.le le_rfl
        have B := chordG (q :: rest) hs' hm' (u := (q.1 : F)) (v := v) (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]) hv' (List.cons_ne_nil _ _) h1.le
        rw [← tail_eq v h1.le, ← tail_eq (q.1 : F) le_rfl] at B
        constructor
        · nlinarith [A.1, B.1]
        · nlinarith [A.2, B.2]

end Table2

end Englib
