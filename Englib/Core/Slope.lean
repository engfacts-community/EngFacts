/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Derivative

/-!
# Slopes of formulas

For two values `s` and `t` of input `k` (the other inputs fixed), a formula changes by
`σ · (t − s)` for some number `σ`: its slope between the two points. `Formula.slope box k f` is a
range that holds every such `σ` for points in the box. It is computed with exact fractions, by
rules like those of derivatives (a product, a quotient, a chain), and the mean value theorem.

Unlike a derivative, a slope also exists for a table: between two points, the value of a table
rises at a rate between its smallest and its largest segment slope. So if the slope range stays
above 0, the formula strictly grows in input `k`, even when it reads a table: an equation
`f = 0` then has at most one root.

## Main definitions

* `Formula.slope box k f`: a range of slopes of `f` in input `k` on the box.

## Main statements

* `Formula.slope_mem`: **between two points of the box, `f` changes by `σ (t − s)` with `σ` in
  the slope range**.
* `Formula.strictMonoOn_of_slope`, `Formula.strictAntiOn_of_slope`: **a slope range above 0
  (below 0) means `f` strictly grows (falls)**.

## Implementation notes

For `exp`, `log`, `√`, powers, `sin`, `cos`, `arctan` and `arcsin` the slope is the derivative at
some point between (the mean value theorem), so the range of the derivative on the input range is
used. A table uses the smallest and largest of its segment slopes; a range outside the table is
refused.

## Tags

slope, divided difference, mean value theorem, monotone, unique root, interval arithmetic
-/

namespace Englib

namespace Formula

/-- Range of `sin` on `A` (as for the formula `sin`). -/
def sinRange (A : Interval ℚ) : Interval ℚ :=
  meet (trigI TrigBounds.sinApprox A) (sinAt (center A) (radius A))

/-- Range of `cos` on `A` (as for the formula `cos`). -/
def cosRange (A : Interval ℚ) : Interval ℚ :=
  meet (trigI TrigBounds.cosApprox A) (cosAt (center A) (radius A))

lemma mem_sinRange {y : ℝ} {A : Interval ℚ} (hy : Interval.Mem y (toR A)) :
    Interval.Mem (Real.sin y) (toR (sinRange A)) :=
  mem_meet (mem_trigI Real.abs_sin_sub_sin_le Real.abs_sin_le_one TrigBounds.abs_sin_sub_le hy)
    (mem_sinAt (abs_sub_center hy))

lemma mem_cosRange {y : ℝ} {A : Interval ℚ} (hy : Interval.Mem y (toR A)) :
    Interval.Mem (Real.cos y) (toR (cosRange A)) :=
  mem_meet (mem_trigI Real.abs_cos_sub_cos_le Real.abs_cos_le_one TrigBounds.abs_cos_sub_le hy)
    (mem_cosAt (abs_sub_center hy))

/-- Smallest segment slope of a table (a guess; it is checked). -/
def slopeMin : List (ℚ × ℚ) → ℚ
  | [p, q] => Table.sl p q
  | p :: q :: rest => min (Table.sl p q) (slopeMin (q :: rest))
  | _ => 0

/-- Largest segment slope of a table (a guess; it is checked). -/
def slopeMax : List (ℚ × ℚ) → ℚ
  | [p, q] => Table.sl p q
  | p :: q :: rest => max (Table.sl p q) (slopeMax (q :: rest))
  | _ => 0

/-- Slope range of a table on `A`: the smallest and largest segment slopes, when the table is
sorted and covers `A`. -/
def tableSlope (pts : List (ℚ × ℚ)) (A : Interval ℚ) : Option (Interval ℚ) :=
  if Table.Sorted pts ∧ Table.covers pts A.lo A.hi = true ∧ slopeMin pts ≤ slopeMax pts ∧
      Table.SlopesIn (slopeMin pts) (slopeMax pts) pts then
    some ⟨slopeMin pts, slopeMax pts⟩
  else none

/-- The range of slopes along `x` of every row of a two-input table on `A` (`none` if a row has
none). -/
def xSlopeOf : Table2.Rows → Interval ℚ → Option (Interval ℚ)
  | [], _ => none
  | [p], A => tableSlope p.2 A
  | p :: q :: rest, A =>
    match tableSlope p.2 A, xSlopeOf (q :: rest) A with
    | some D, some E => some ⟨min D.lo E.lo, max D.hi E.hi⟩
    | _, _ => none

/-- A guess for the lowest slope along `y` between two neighbouring rows, for `x` in `A`. -/
def yGuessLo (A : Interval ℚ) : Table2.Rows → ℚ
  | [p, q] => (Table.rangeLo q.2 A.lo A.hi - Table.rangeHi p.2 A.lo A.hi) / (q.1 - p.1)
  | p :: q :: r :: rest =>
    min ((Table.rangeLo q.2 A.lo A.hi - Table.rangeHi p.2 A.lo A.hi) / (q.1 - p.1))
      (yGuessLo A (q :: r :: rest))
  | _ => 0

/-- A guess for the highest slope along `y` between two neighbouring rows, for `x` in `A`. -/
def yGuessHi (A : Interval ℚ) : Table2.Rows → ℚ
  | [p, q] => (Table.rangeHi q.2 A.lo A.hi - Table.rangeLo p.2 A.lo A.hi) / (q.1 - p.1)
  | p :: q :: r :: rest =>
    max ((Table.rangeHi q.2 A.lo A.hi - Table.rangeLo p.2 A.lo A.hi) / (q.1 - p.1))
      (yGuessHi A (q :: r :: rest))
  | _ => 0

/-- Between any two neighbouring rows, for `x` in `A`, the value rises by between `m` and `M`
per unit of `y` (checked from the ranges of the rows). -/
def YSlopesIn (m M : ℚ) (A : Interval ℚ) (rows : Table2.Rows) : Prop :=
  rows.IsChain fun p q =>
    m * (q.1 - p.1) ≤ Table.rangeLo q.2 A.lo A.hi - Table.rangeHi p.2 A.lo A.hi ∧
      Table.rangeHi q.2 A.lo A.hi - Table.rangeLo p.2 A.lo A.hi ≤ M * (q.1 - p.1)

instance (m M : ℚ) (A : Interval ℚ) (rows : Table2.Rows) : Decidable (YSlopesIn m M A rows) := by
  unfold YSlopesIn; infer_instance

/-- Slope range of a two-input table read at `(a, b)`, with `a` in `A` (slope `Sa`) and `b` in
`B` (slope `Sb`): `Rx · Sa + Ry · Sb`, with `Rx` the slopes along `x` of the rows and `Ry` the
slopes along `y` between rows. -/
def table2Slope (rows : Table2.Rows) (A B Sa Sb : Interval ℚ) : Option (Interval ℚ) :=
  if Table2.Sorted rows ∧ Table2.covers rows A.lo A.hi B.lo B.hi = true ∧
      yGuessLo A rows ≤ yGuessHi A rows ∧ YSlopesIn (yGuessLo A rows) (yGuessHi A rows) A rows then
    match xSlopeOf rows A with
    | some R => some (Interval.add (Interval.mul R Sa)
        (Interval.mul ⟨yGuessLo A rows, yGuessHi A rows⟩ Sb))
    | none => none
  else none

/-- A range of slopes of a formula in input `k` on the box. -/
def slope (box : Array (Interval ℚ)) (k : ℕ) : Formula → Option (Interval ℚ)
  | var i => some (Interval.const (if i = k then 1 else 0))
  | const _ => some (Interval.const 0)
  | pi => some (Interval.const 0)
  | add a b =>
    match slope box k a, slope box k b with
    | some S, some T => some (Interval.add S T)
    | _, _ => none
  | sub a b =>
    match slope box k a, slope box k b with
    | some S, some T => some (Interval.sub S T)
    | _, _ => none
  | neg a =>
    match slope box k a with
    | some S => some (Interval.neg S)
    | none => none
  | mul a b =>
    match slope box k a, slope box k b, enclose box a, enclose box b with
    | some Sa, some Sb, some A, some B =>
      some (Interval.add (Interval.mul A Sb) (Interval.mul B Sa))
    | _, _, _, _ => none
  | div a b =>
    match slope box k a, slope box k b, enclose box a, enclose box b with
    | some Sa, some Sb, some A, some B =>
      divI (Interval.sub (Interval.mul Sa B) (Interval.mul A Sb)) (Interval.mul B B)
    | _, _, _, _ => none
  | pow a n =>
    match slope box k a, enclose box a with
    | some Sa, some A =>
      some (Interval.mul (Interval.mul (Interval.const n) (powI A (n - 1))) Sa)
    | _, _ => none
  | sqrt a =>
    match slope box k a, enclose box a with
    | some Sa, some A =>
      match sqrtI A with
      | some Q =>
        match divI (Interval.const 1) (Interval.mul (Interval.const 2) Q) with
        | some D => some (Interval.mul D Sa)
        | none => none
      | none => none
    | _, _ => none
  | exp a =>
    match slope box k a, enclose box a with
    | some Sa, some A => some (Interval.mul (expI A) Sa)
    | _, _ => none
  | log a =>
    match slope box k a, enclose box a with
    | some Sa, some A =>
      match divI (Interval.const 1) A with
      | some D => some (Interval.mul D Sa)
      | none => none
    | _, _ => none
  | sin a =>
    match slope box k a, enclose box a with
    | some Sa, some A => some (Interval.mul (cosRange A) Sa)
    | _, _ => none
  | cos a =>
    match slope box k a, enclose box a with
    | some Sa, some A => some (Interval.mul (Interval.neg (sinRange A)) Sa)
    | _, _ => none
  | table a pts =>
    match slope box k a, enclose box a with
    | some Sa, some A =>
      match tableSlope pts A with
      | some D => some (Interval.mul D Sa)
      | none => none
    | _, _ => none
  | table2 a b rows =>
    match slope box k a, enclose box a, slope box k b, enclose box b with
    | some Sa, some A, some Sb, some B => table2Slope rows A B Sa Sb
    | _, _, _, _ => none
  | atan a =>
    match slope box k a, enclose box a with
    | some Sa, some A =>
      match divI (Interval.const 1) (Interval.add (Interval.const 1) (powI A 2)) with
      | some D => some (Interval.mul D Sa)
      | none => none
    | _, _ => none
  | asin a =>
    match slope box k a, enclose box a with
    | some Sa, some A =>
      match sqrtI (Interval.sub (Interval.const 1) (powI A 2)) with
      | some Q =>
        match divI (Interval.const 1) Q with
        | some D => some (Interval.mul D Sa)
        | none => none
      | none => none
    | _, _ => none

/-- The mean value theorem with ranges: if `φ` has a derivative in `D` at every point of `A`, then
between two points of `A` it changes by `d` times the change of its argument, with `d` in `D`. -/
lemma mvt_mem {φ φ' : ℝ → ℝ} {A D : Interval ℚ}
    (hd : ∀ ξ, Interval.Mem ξ (toR A) → HasDerivAt φ (φ' ξ) ξ ∧ Interval.Mem (φ' ξ) (toR D))
    {u v : ℝ} (hu : Interval.Mem u (toR A)) (hv : Interval.Mem v (toR A)) :
    ∃ d, Interval.Mem d (toR D) ∧ φ v - φ u = d * (v - u) := by
  have key : ∀ a b, Interval.Mem a (toR A) → Interval.Mem b (toR A) → a < b →
      ∃ d, Interval.Mem d (toR D) ∧ φ b - φ a = d * (b - a) := by
    intro a b ha hb hab
    have hsub : ∀ ξ ∈ Set.Icc a b, Interval.Mem ξ (toR A) := fun ξ hξ =>
      ⟨ha.1.trans hξ.1, hξ.2.trans hb.2⟩
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope φ φ' hab
      (fun ξ hξ => (hd ξ (hsub ξ hξ)).1.continuousAt.continuousWithinAt)
      (fun ξ hξ => (hd ξ (hsub ξ (Set.Ioo_subset_Icc_self hξ))).1)
    refine ⟨φ' c, (hd c (hsub c (Set.Ioo_subset_Icc_self hc))).2, ?_⟩
    rw [e]
    field_simp [(sub_pos.2 hab).ne']
  rcases lt_trichotomy u v with h | h | h
  · exact key u v hu hv h
  · subst h
    exact ⟨φ' u, (hd u hu).2, by simp⟩
  · obtain ⟨d, hdm, e⟩ := key v u hv hu h
    refine ⟨d, hdm, ?_⟩
    rw [show d * (v - u) = -(d * (u - v)) by ring]
    linarith

/-- A function whose rise over every interval of `A` lies between `m` and `M` per unit changes by
`d` times the change of its argument, with `m ≤ d ≤ M`. -/
lemma exists_slope_of_bounds {g : ℝ → ℝ} {m M : ℝ} (hmM : m ≤ M)
    (hb : ∀ a b, a ≤ b → m * (b - a) ≤ g b - g a ∧ g b - g a ≤ M * (b - a)) (u v : ℝ) :
    ∃ d, m ≤ d ∧ d ≤ M ∧ g v - g u = d * (v - u) := by
  have key : ∀ a b, a < b → ∃ d, m ≤ d ∧ d ≤ M ∧ g b - g a = d * (b - a) := by
    intro a b hab
    have hp : 0 < b - a := sub_pos.2 hab
    obtain ⟨h1, h2⟩ := hb a b hab.le
    refine ⟨(g b - g a) / (b - a), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hp]; exact h1
    · rw [div_le_iff₀ hp]; exact h2
    · field_simp
  rcases lt_trichotomy u v with h | h | h
  · exact key u v h
  · subst h
    exact ⟨m, le_rfl, hmM, by simp⟩
  · obtain ⟨d, h1, h2, e⟩ := key v u h
    refine ⟨d, h1, h2, ?_⟩
    rw [show d * (v - u) = -(d * (u - v)) by ring]
    linarith

/-- What `covers` gives. -/
lemma covers_spec {pts : List (ℚ × ℚ)} {a b : ℚ} (h : Table.covers pts a b = true) :
    (∀ p ∈ pts.head?, p.1 ≤ a) ∧ (∀ q ∈ pts.getLast?, b ≤ q.1) ∧ pts ≠ [] := by
  unfold Table.covers at h
  cases h1 : pts.head? <;> cases h2 : pts.getLast? <;> rw [h1, h2] at h <;>
    simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  refine ⟨fun p hp => ?_, fun q hq => ?_, ?_⟩
  · simp only [Option.mem_def, Option.some.injEq] at hp
    subst hp; exact h.1
  · simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq; exact h.2
  · intro e; simp [e] at h1

/-- A table changes by `d` times the change of its argument, with `d` in its slope range, between
two points of a range it covers. -/
lemma table_slope_mem {pts : List (ℚ × ℚ)} {A D : Interval ℚ} (h : tableSlope pts A = some D)
    {u v : ℝ} (hu : Interval.Mem u (toR A)) (hv : Interval.Mem v (toR A)) :
    ∃ d, Interval.Mem d (toR D) ∧ Table.interp pts v - Table.interp pts u = d * (v - u) := by
  unfold tableSlope at h
  split_ifs at h with hc
  cases h
  obtain ⟨hs, hcov, hmM, hsl⟩ := hc
  obtain ⟨h1, h2, hne⟩ := covers_spec hcov
  have hb : ∀ a b : ℝ, Interval.Mem a (toR A) → Interval.Mem b (toR A) → a ≤ b →
      ((slopeMin pts : ℚ) : ℝ) * (b - a) ≤ Table.interp pts b - Table.interp pts a ∧
        Table.interp pts b - Table.interp pts a ≤ ((slopeMax pts : ℚ) : ℝ) * (b - a) := by
    intro a b ha hb hab
    refine Table.chord_bounds pts hs hsl (fun p hp => ?_) (fun q hq => ?_) hne hab
    · have : ((p.1 : ℚ) : ℝ) ≤ ((A.lo : ℚ) : ℝ) := by exact_mod_cast h1 p hp
      exact this.trans ha.1
    · have : ((A.hi : ℚ) : ℝ) ≤ ((q.1 : ℚ) : ℝ) := by exact_mod_cast h2 q hq
      exact hb.2.trans this
  -- restrict to the two points
  have hmM' : ((slopeMin pts : ℚ) : ℝ) ≤ ((slopeMax pts : ℚ) : ℝ) := by exact_mod_cast hmM
  rcases le_total u v with huv | hvu
  · obtain ⟨b1, b2⟩ := hb u v hu hv huv
    rcases huv.lt_or_eq with hlt | heq
    · have hp : 0 < v - u := sub_pos.2 hlt
      refine ⟨(Table.interp pts v - Table.interp pts u) / (v - u), ⟨?_, ?_⟩, ?_⟩
      · change ((slopeMin pts : ℚ) : ℝ) ≤ _
        rw [le_div_iff₀ hp]; exact b1
      · change _ ≤ ((slopeMax pts : ℚ) : ℝ)
        rw [div_le_iff₀ hp]; exact b2
      · field_simp
    · subst heq
      exact ⟨(slopeMin pts : ℝ), ⟨le_rfl, hmM'⟩, by simp⟩
  · obtain ⟨b1, b2⟩ := hb v u hv hu hvu
    rcases hvu.lt_or_eq with hlt | heq
    · have hp : 0 < u - v := sub_pos.2 hlt
      refine ⟨(Table.interp pts u - Table.interp pts v) / (u - v), ⟨?_, ?_⟩, ?_⟩
      · change ((slopeMin pts : ℚ) : ℝ) ≤ _
        rw [le_div_iff₀ hp]; exact b1
      · change _ ≤ ((slopeMax pts : ℚ) : ℝ)
        rw [div_le_iff₀ hp]; exact b2
      · field_simp
        ring
    · subst heq
      exact ⟨(slopeMin pts : ℝ), ⟨le_rfl, hmM'⟩, by simp⟩

/-- Chain step: if `a` changes by `σ (t − s)` with `σ` in `Sa`, and `φ` changes by `d` times the
change of its argument with `d` in `D`, then `φ ∘ a` changes by `σ' (t − s)` with `σ'` in
`D · Sa`. -/
lemma chain {φ : ℝ → ℝ} {D Sa : Interval ℚ} {as at' s t : ℝ}
    (hφ : ∃ d, Interval.Mem d (toR D) ∧ φ at' - φ as = d * (at' - as))
    (ha : ∃ σ, Interval.Mem σ (toR Sa) ∧ at' - as = σ * (t - s)) :
    ∃ σ, Interval.Mem σ (toR (Interval.mul D Sa)) ∧ φ at' - φ as = σ * (t - s) := by
  obtain ⟨σ, hσ, e⟩ := ha
  obtain ⟨d, hd, e2⟩ := hφ
  refine ⟨d * σ, by rw [toR_mul]; exact Interval.mem_mul hd hσ, ?_⟩
  rw [e2, e]; ring

lemma mem_one : Interval.Mem (1 : ℝ) (toR (Interval.const 1)) := by
  rw [toR_const]; simpa using Interval.mem_const (1 : ℝ)

/-- Every row's slope range lies within `xSlopeOf`, which has a low end at most its high end. -/
lemma xSlopeOf_spec {A R : Interval ℚ} : ∀ {rows : Table2.Rows}, xSlopeOf rows A = some R →
    rows ≠ [] ∧ R.lo ≤ R.hi ∧
      ∀ r ∈ rows, ∃ D, tableSlope r.2 A = some D ∧ R.lo ≤ D.lo ∧ D.hi ≤ R.hi
  | [], h => by simp [xSlopeOf] at h
  | [p], h => by
    simp only [xSlopeOf] at h
    have hD := h
    unfold tableSlope at hD
    split_ifs at hD with hc
    cases hD
    refine ⟨List.cons_ne_nil _ _, hc.2.2.1, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨_, h, le_rfl, le_rfl⟩
  | p :: q :: rest, h => by
    simp only [xSlopeOf] at h
    cases h1 : tableSlope p.2 A <;> cases h2 : xSlopeOf (q :: rest) A <;> rw [h1, h2] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    rename_i D E
    subst h
    obtain ⟨-, hE, hrest⟩ := xSlopeOf_spec h2
    refine ⟨List.cons_ne_nil _ _, (min_le_right _ _).trans (hE.trans (le_max_right _ _)),
      fun r hr => ?_⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨D, h1, min_le_left _ _, le_max_left _ _⟩
    · obtain ⟨D', h3, h4, h5⟩ := hrest r hr
      exact ⟨D', h3, (min_le_right _ _).trans h4, h5.trans (le_max_right _ _)⟩

/-- A change `d` bounded by `lo (v − u)` and `hi (v − u)` is `ρ (v − u)` with `ρ` in `[lo, hi]`. -/
lemma of_chord {lo hi d u v : ℝ} (hlh : lo ≤ hi) (huv : u ≤ v)
    (hb : lo * (v - u) ≤ d ∧ d ≤ hi * (v - u)) : ∃ ρ, lo ≤ ρ ∧ ρ ≤ hi ∧ d = ρ * (v - u) := by
  rcases huv.lt_or_eq with h | h
  · have hp : 0 < v - u := sub_pos.2 h
    refine ⟨d / (v - u), ?_, ?_, by field_simp⟩
    · rw [le_div_iff₀ hp]; exact hb.1
    · rw [div_le_iff₀ hp]; exact hb.2
  · subst h
    exact ⟨lo, le_rfl, hlh, by simp at hb ⊢; linarith [hb.1, hb.2]⟩

/-- The checked rational bounds between neighbouring rows hold for the rows read at any `x` in
`A`. -/
lemma ySlopes_real {m M : ℚ} {A : Interval ℚ} {x : ℝ} (hx : Interval.Mem x (toR A)) :
    ∀ {rows : Table2.Rows}, (∀ r ∈ rows, Table.Sorted r.2) → YSlopesIn m M A rows →
    rows.IsChain (fun p q => (m : ℝ) * ((q.1 : ℝ) - p.1) ≤
        Table.interp q.2 x - Table.interp p.2 x ∧
      Table.interp q.2 x - Table.interp p.2 x ≤ (M : ℝ) * ((q.1 : ℝ) - p.1))
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | p :: q :: rest, hs, h => by
    have h0 := (List.isChain_cons_cons.1 h).1
    have rq := Table.mem_range q.2 (hs q (by simp)) hx.1 hx.2
    have rp := Table.mem_range p.2 (hs p (by simp)) hx.1 hx.2
    simp only [toR] at rq rp
    rw [← Table.cast_rangeLo, ← Table.cast_rangeHi] at rq rp
    have c1 : ((m * (q.1 - p.1) : ℚ) : ℝ) ≤
        ((Table.rangeLo q.2 A.lo A.hi - Table.rangeHi p.2 A.lo A.hi : ℚ) : ℝ) := by
      exact_mod_cast h0.1
    have c2 : ((Table.rangeHi q.2 A.lo A.hi - Table.rangeLo p.2 A.lo A.hi : ℚ) : ℝ) ≤
        ((M * (q.1 - p.1) : ℚ) : ℝ) := by exact_mod_cast h0.2
    push_cast at c1 c2
    refine List.IsChain.cons_cons ⟨by linarith [rq.1, rp.2], by linarith [rq.2, rp.1]⟩ ?_
    exact ySlopes_real hx (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      (List.isChain_cons_cons.1 h).2

/-- **A two-input table changes by `σ (t − s)` with `σ` in its slope range**, when its inputs
change by `σa (t − s)` and `σb (t − s)` with `σa`, `σb` in their slope ranges. -/
lemma table2_slope_mem {rows : Table2.Rows} {A B Sa Sb S : Interval ℚ}
    (h : table2Slope rows A B Sa Sb = some S) {as at' bs bt s t : ℝ}
    (has : Interval.Mem as (toR A)) (hat : Interval.Mem at' (toR A))
    (hbs : Interval.Mem bs (toR B)) (hbt : Interval.Mem bt (toR B))
    (ha : ∃ σ, Interval.Mem σ (toR Sa) ∧ at' - as = σ * (t - s))
    (hb : ∃ σ, Interval.Mem σ (toR Sb) ∧ bt - bs = σ * (t - s)) :
    ∃ σ, Interval.Mem σ (toR S) ∧
      Table2.interp rows at' bt - Table2.interp rows as bs = σ * (t - s) := by
  unfold table2Slope at h
  split_ifs at h with hc
  obtain ⟨hsort, hcov, hmM, hY⟩ := hc
  cases hR : xSlopeOf rows A <;> rw [hR] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
  rename_i R
  subst h
  obtain ⟨hne, hRlh, hrows⟩ := xSlopeOf_spec hR
  set m := yGuessLo A rows
  set M := yGuessHi A rows
  -- Coverage: the rows span `B`.
  have hcovY : Table.covers (rows.map fun r => (r.1, (0 : ℚ))) B.lo B.hi = true := by
    simp only [Table2.covers, Bool.and_eq_true] at hcov; exact hcov.1
  obtain ⟨hfirst, hlast, -⟩ := covers_spec hcovY
  have hhead : ∀ y : ℝ, Interval.Mem y (toR B) → ∀ r ∈ rows.head?, ((r.1 : ℚ) : ℝ) ≤ y := by
    intro y hy r hr
    have : r.1 ≤ B.lo := hfirst (r.1, 0) (by
      rw [List.head?_map]; exact Option.mem_map_of_mem _ hr)
    exact (show ((r.1 : ℚ) : ℝ) ≤ (B.lo : ℝ) by exact_mod_cast this).trans hy.1
  have htail : ∀ y : ℝ, Interval.Mem y (toR B) → ∀ r ∈ rows.getLast?, y ≤ ((r.1 : ℚ) : ℝ) := by
    intro y hy r hr
    have : B.hi ≤ r.1 := hlast (r.1, 0) (by
      rw [List.getLast?_map]; exact Option.mem_map_of_mem _ hr)
    exact hy.2.trans (show ((B.hi : ℚ) : ℝ) ≤ (r.1 : ℝ) by exact_mod_cast this)
  -- Along `x`, at `y = bt`.
  have hX : ∃ ρ, Interval.Mem ρ (toR R) ∧
      Table2.interp rows at' bt - Table2.interp rows as bt = ρ * (at' - as) := by
    by_cases he : at' = as
    · refine ⟨R.lo, ⟨le_rfl, show ((R.lo : ℚ) : ℝ) ≤ ((R.hi : ℚ) : ℝ) by exact_mod_cast hRlh⟩,
        by rw [he]; ring⟩
    · have hd : at' - as ≠ 0 := sub_ne_zero.2 he
      refine ⟨(Table2.interp rows at' bt - Table2.interp rows as bt) / (at' - as), ?_,
        by field_simp⟩
      rw [Table2.interp_eq, Table2.interp_eq, ← Table2.interpG_sub_div]
      refine Table2.interpG_between rows hsort.1 hne (fun r hr => ?_) (hhead bt hbt)
      obtain ⟨D, hD, hlo, hhi⟩ := hrows r hr
      obtain ⟨d, hdm, e⟩ := table_slope_mem hD has hat
      rw [e, mul_div_assoc, div_self hd, mul_one]
      exact ⟨(show ((R.lo : ℚ) : ℝ) ≤ D.lo by exact_mod_cast hlo).trans hdm.1,
        hdm.2.trans (show ((D.hi : ℚ) : ℝ) ≤ R.hi by exact_mod_cast hhi)⟩
  -- Along `y`, at `x = as`.
  have hY' : ∃ ρ, (m : ℝ) ≤ ρ ∧ ρ ≤ M ∧
      Table2.interp rows as bt - Table2.interp rows as bs = ρ * (bt - bs) := by
    have hch := ySlopes_real has hsort.2 hY
    have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have chord : ∀ u v : ℝ, Interval.Mem u (toR B) → Interval.Mem v (toR B) → u ≤ v →
        (m : ℝ) * (v - u) ≤ Table2.interp rows as v - Table2.interp rows as u ∧
          Table2.interp rows as v - Table2.interp rows as u ≤ (M : ℝ) * (v - u) := by
      intro u v hu hv huv
      rw [Table2.interp_eq, Table2.interp_eq]
      exact Table2.chordG rows hsort.1 hch (hhead u hu) (htail v hv) hne huv
    rcases le_total bs bt with hle | hle
    · exact of_chord hmM' hle (chord bs bt hbs hbt hle)
    · obtain ⟨ρ, h1, h2, e⟩ := of_chord hmM' hle (chord bt bs hbt hbs hle)
      exact ⟨ρ, h1, h2, by linarith⟩
  obtain ⟨ρx, hρx, ex⟩ := hX
  obtain ⟨ρy, hρy1, hρy2, ey⟩ := hY'
  obtain ⟨σa, hσa, ea⟩ := ha
  obtain ⟨σb, hσb, eb⟩ := hb
  refine ⟨ρx * σa + ρy * σb, ?_, ?_⟩
  · rw [toR_add, toR_mul, toR_mul]
    exact Interval.mem_add (Interval.mem_mul hρx hσa)
      (Interval.mem_mul (show Interval.Mem ρy (toR ⟨m, M⟩) from ⟨hρy1, hρy2⟩) hσb)
  · have : Table2.interp rows at' bt - Table2.interp rows as bs =
        (Table2.interp rows at' bt - Table2.interp rows as bt) +
          (Table2.interp rows as bt - Table2.interp rows as bs) := by ring
    rw [this, ex, ey, ea, eb]; ring

/-- **Between two points of the box, `f` changes by `σ (t − s)` with `σ` in the slope range.** -/
theorem slope_mem {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {s t : ℝ}
    (hs : InBox box (Function.update x0 k s)) (ht : InBox box (Function.update x0 k t)) :
    ∀ (f : Formula) {S : Interval ℚ}, slope box k f = some S →
      ∃ σ, Interval.Mem σ (toR S) ∧
        eval (Function.update x0 k t) f - eval (Function.update x0 k s) f = σ * (t - s)
  | var i, S, h => by
    simp only [slope, Option.some.injEq] at h
    subst h
    by_cases hi : i = k
    · subst hi
      refine ⟨1, ?_, by simp [eval]⟩
      simpa using mem_one
    · refine ⟨0, ?_, by simp [eval, Function.update_of_ne hi]⟩
      rw [toR_const]; simpa [hi] using Interval.mem_const (0 : ℝ)
  | const q, S, h => by
    simp only [slope, Option.some.injEq] at h
    subst h
    exact ⟨0, by rw [toR_const]; simpa using Interval.mem_const (0 : ℝ), by simp [eval]⟩
  | pi, S, h => by
    simp only [slope, Option.some.injEq] at h
    subst h
    exact ⟨0, by rw [toR_const]; simpa using Interval.mem_const (0 : ℝ), by simp [eval]⟩
  | add a b, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨σa, h1, e1⟩ := slope_mem hs ht a ha
    obtain ⟨σb, h2, e2⟩ := slope_mem hs ht b hb
    refine ⟨σa + σb, by rw [toR_add]; exact Interval.mem_add h1 h2, ?_⟩
    simp only [eval]
    linear_combination e1 + e2
  | sub a b, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨σa, h1, e1⟩ := slope_mem hs ht a ha
    obtain ⟨σb, h2, e2⟩ := slope_mem hs ht b hb
    refine ⟨σa - σb, by rw [toR_sub]; exact Interval.mem_sub h1 h2, ?_⟩
    simp only [eval]
    linear_combination e1 - e2
  | neg a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨σa, h1, e1⟩ := slope_mem hs ht a ha
    refine ⟨-σa, by rw [toR_neg]; exact Interval.mem_neg h1, ?_⟩
    simp only [eval]
    linear_combination -e1
  | mul a b, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> cases hA : enclose box a <;>
      cases hB : enclose box b <;> rw [ha, hb, hA, hB] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨σa, h1, e1⟩ := slope_mem hs ht a ha
    obtain ⟨σb, h2, e2⟩ := slope_mem hs ht b hb
    refine ⟨eval (Function.update x0 k t) a * σb + eval (Function.update x0 k s) b * σa, ?_, ?_⟩
    · rw [toR_add, toR_mul, toR_mul]
      exact Interval.mem_add (Interval.mem_mul (mem_enclose ht a hA) h2)
        (Interval.mem_mul (mem_enclose hs b hB) h1)
    · simp only [eval]
      linear_combination eval (Function.update x0 k t) a * e2 +
        eval (Function.update x0 k s) b * e1
  | div a b, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> cases hA : enclose box a <;>
      cases hB : enclose box b <;> rw [ha, hb, hA, hB] at h <;>
      simp only [reduceCtorEq] at h
    rename_i Sa Sb A B
    obtain ⟨σa, h1, e1⟩ := slope_mem hs ht a ha
    obtain ⟨σb, h2, e2⟩ := slope_mem hs ht b hb
    set at' := eval (Function.update x0 k t) a
    set as := eval (Function.update x0 k s) a
    set bt := eval (Function.update x0 k t) b
    set bs := eval (Function.update x0 k s) b
    have hbb : Interval.Mem (bt * bs) (toR (Interval.mul B B)) := by
      rw [toR_mul]; exact Interval.mem_mul (mem_enclose ht b hB) (mem_enclose hs b hB)
    have hnum : Interval.Mem (σa * bs - as * σb)
        (toR (Interval.sub (Interval.mul Sa B) (Interval.mul A Sb))) := by
      rw [toR_sub, toR_mul, toR_mul]
      exact Interval.mem_sub (Interval.mem_mul h1 (mem_enclose hs b hB))
        (Interval.mem_mul (mem_enclose hs a hA) h2)
    have hne : bt * bs ≠ 0 := divI_ne_zero h hbb
    have hbt : bt ≠ 0 := left_ne_zero_of_mul hne
    have hbs : bs ≠ 0 := right_ne_zero_of_mul hne
    refine ⟨(σa * bs - as * σb) / (bt * bs), mem_divI hnum hbb h, ?_⟩
    simp only [eval]
    change at' / bt - as / bs = _
    field_simp
    linear_combination bs * e1 - as * e2
  | pow a n, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    refine chain (φ := fun y => y ^ n) (mvt_mem (φ' := fun ξ => (n : ℝ) * ξ ^ (n - 1))
      (fun ξ hξ => ⟨hasDerivAt_pow n ξ, ?_⟩)
      (mem_enclose hs a hA) (mem_enclose ht a hA)) (slope_mem hs ht a ha)
    rw [toR_mul, toR_const]
    exact Interval.mem_mul (by simpa using Interval.mem_const (n : ℝ)) (mem_powI hξ _)
  | sqrt a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hQ : sqrtI ‹Interval ℚ› <;> rw [hQ] at h <;> simp only [reduceCtorEq] at h
    cases hD : divI (Interval.const 1) (Interval.mul (Interval.const 2) ‹Interval ℚ›) <;>
      rw [hD] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rename_i Sa A Q D
    refine chain (φ := Real.sqrt) (mvt_mem (φ' := fun ξ => 1 / (2 * Real.sqrt ξ))
      (fun ξ hξ => ?_) (mem_enclose hs a hA)
      (mem_enclose ht a hA)) (slope_mem hs ht a ha)
    have hm : Interval.Mem (2 * Real.sqrt ξ) (toR (Interval.mul (Interval.const 2) Q)) := by
      rw [toR_mul, toR_const]
      exact Interval.mem_mul (by simpa using Interval.mem_const (2 : ℝ)) (mem_sqrtI hξ hQ)
    have hne : 2 * Real.sqrt ξ ≠ 0 := divI_ne_zero hD hm
    have h0 : ξ ≠ 0 := by intro e; simp [e] at hne
    exact ⟨Real.hasDerivAt_sqrt h0, mem_divI mem_one hm hD⟩
  | exp a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact chain (φ := Real.exp) (mvt_mem (fun ξ hξ => ⟨Real.hasDerivAt_exp ξ, mem_expI hξ⟩)
      (mem_enclose hs a hA) (mem_enclose ht a hA)) (slope_mem hs ht a ha)
  | log a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hD : divI (Interval.const 1) ‹Interval ℚ› <;> rw [hD] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    refine chain (φ := Real.log) (mvt_mem (φ' := fun ξ => ξ⁻¹)
      (fun ξ hξ => ?_) (mem_enclose hs a hA)
      (mem_enclose ht a hA)) (slope_mem hs ht a ha)
    have hne : ξ ≠ 0 := divI_ne_zero hD hξ
    have := mem_divI mem_one hξ hD
    rw [one_div] at this
    exact ⟨Real.hasDerivAt_log hne, this⟩
  | sin a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact chain (φ := Real.sin) (mvt_mem (fun ξ hξ => ⟨Real.hasDerivAt_sin ξ, mem_cosRange hξ⟩)
      (mem_enclose hs a hA) (mem_enclose ht a hA)) (slope_mem hs ht a ha)
  | cos a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact chain (φ := Real.cos) (mvt_mem (fun ξ hξ => ⟨Real.hasDerivAt_cos ξ,
      by rw [toR_neg]; exact Interval.mem_neg (mem_sinRange hξ)⟩)
      (mem_enclose hs a hA) (mem_enclose ht a hA)) (slope_mem hs ht a ha)
  | table a pts, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hD : tableSlope pts ‹Interval ℚ› <;> rw [hD] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact chain (φ := Table.interp pts) (table_slope_mem hD (mem_enclose hs a hA)
      (mem_enclose ht a hA)) (slope_mem hs ht a ha)
  | table2 a b rows, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> cases hb : slope box k b <;>
      cases hB : enclose box b <;> rw [ha, hA, hb, hB] at h <;> simp only [reduceCtorEq] at h
    exact table2_slope_mem h (mem_enclose hs a hA) (mem_enclose ht a hA) (mem_enclose hs b hB)
      (mem_enclose ht b hB) (slope_mem hs ht a ha) (slope_mem hs ht b hb)
  | atan a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hD : divI (Interval.const 1) (Interval.add (Interval.const 1) (powI ‹Interval ℚ› 2)) <;>
      rw [hD] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    refine chain (φ := Real.arctan) (mvt_mem (φ' := fun ξ => 1 / (1 + ξ ^ 2))
      (fun ξ hξ => ⟨Real.hasDerivAt_arctan ξ, ?_⟩)
      (mem_enclose hs a hA) (mem_enclose ht a hA)) (slope_mem hs ht a ha)
    refine mem_divI mem_one ?_ hD
    rw [toR_add]
    exact Interval.mem_add mem_one (mem_powI hξ 2)
  | asin a, S, h => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hQ : sqrtI (Interval.sub (Interval.const 1) (powI ‹Interval ℚ› 2)) <;> rw [hQ] at h <;>
      simp only [reduceCtorEq] at h
    cases hD : divI (Interval.const 1) ‹Interval ℚ› <;> rw [hD] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rename_i Sa A Q D
    refine chain (φ := Real.arcsin) (mvt_mem (φ' := fun ξ => 1 / Real.sqrt (1 - ξ ^ 2))
      (fun ξ hξ => ?_) (mem_enclose hs a hA)
      (mem_enclose ht a hA)) (slope_mem hs ht a ha)
    have hm : Interval.Mem (Real.sqrt (1 - ξ ^ 2)) (toR Q) := by
      refine mem_sqrtI ?_ hQ
      rw [toR_sub]
      exact Interval.mem_sub mem_one (mem_powI hξ 2)
    have hne : Real.sqrt (1 - ξ ^ 2) ≠ 0 := divI_ne_zero hD hm
    have hpos : 0 < 1 - ξ ^ 2 := by
      by_contra hc
      exact hne (Real.sqrt_eq_zero'.2 (not_lt.1 hc))
    have h1 : ξ ≠ -1 := by intro e; rw [e] at hpos; norm_num at hpos
    have h2 : ξ ≠ 1 := by intro e; rw [e] at hpos; norm_num at hpos
    exact ⟨Real.hasDerivAt_arcsin h1 h2, mem_divI mem_one hm hD⟩

/-- **A slope range above 0 means the formula strictly grows on `[a, b]`** in input `k`. -/
theorem strictMonoOn_of_slope {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, InBox box (Function.update x0 k t)) {f : Formula}
    {S : Interval ℚ} (hS : slope box k f = some S) (hpos : 0 < S.lo) :
    StrictMonoOn (fun t => eval (Function.update x0 k t) f) (Set.Icc a b) := by
  intro s hs t ht hst
  obtain ⟨σ, hσ, e⟩ := slope_mem (hx s hs) (hx t ht) f hS
  have hl : ((S.lo : ℚ) : ℝ) ≤ σ := hσ.1
  have h1 : (0 : ℝ) < σ := lt_of_lt_of_le (by exact_mod_cast hpos) hl
  have h2 : 0 < σ * (t - s) := mul_pos h1 (sub_pos.2 hst)
  simp only
  linarith

/-- **A slope range below 0 means the formula strictly falls on `[a, b]`** in input `k`. -/
theorem strictAntiOn_of_slope {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {a b : ℝ}
    (hx : ∀ t ∈ Set.Icc a b, InBox box (Function.update x0 k t)) {f : Formula}
    {S : Interval ℚ} (hS : slope box k f = some S) (hneg : S.hi < 0) :
    StrictAntiOn (fun t => eval (Function.update x0 k t) f) (Set.Icc a b) := by
  intro s hs t ht hst
  obtain ⟨σ, hσ, e⟩ := slope_mem (hx s hs) (hx t ht) f hS
  have hh : σ ≤ ((S.hi : ℚ) : ℝ) := hσ.2
  have h1 : σ < 0 := lt_of_le_of_lt hh (by exact_mod_cast hneg)
  have h2 : σ * (t - s) < 0 := mul_neg_of_neg_of_pos h1 (sub_pos.2 hst)
  simp only
  linarith

/-! ### Strictly rising or falling, checked piece by piece -/

/-- The range `S` is above 0 (`up`) or below 0 (not `up`). -/
def signOk (up : Bool) (S : Interval ℚ) : Bool :=
  if up then decide (0 < S.lo) else decide (S.hi < 0)

/-- On the box, the slope range or the derivative range keeps one sign: above 0 (`up`) or below 0
(not `up`). -/
def slopeSignOk (f : Formula) (k : ℕ) (up : Bool) (box : Array (Interval ℚ)) : Bool :=
  (match slope box k f with
    | some S => signOk up S
    | none => false) ||
  (match enclose box f, enclose box (diff k f) with
    | some _, some J => signOk up J
    | _, _ => false)

/-- Width of the slope range of `f` in input `k` on a box (`none` when there is none). -/
def slopeWidth (f : Formula) (k : ℕ) (box : Array (Interval ℚ)) : Option ℚ :=
  (slope box k f).map fun S => S.hi - S.lo

/-- Score of cutting input `i` in two: the larger width of the slope range on the two halves. -/
def cutScore (f : Formula) (k : ℕ) (box : Array (Interval ℚ)) (i : ℕ) : Option ℚ :=
  match box[i]? with
  | some I =>
    if I.lo < I.hi then
      match slopeWidth f k (box.set! i (halves I).1), slopeWidth f k (box.set! i (halves I).2) with
      | some a, some b => some (max a b)
      | _, _ => none
    else none
  | none => none

/-- The input to cut: the one whose cut narrows the slope range most (the widest range when no
cut gives a range). Any choice is sound. -/
def cutIndex (f : Formula) (k : ℕ) (box : Array (Interval ℚ)) : ℕ :=
  let best := (List.range box.size).foldl (fun (best : Option (ℕ × ℚ)) i =>
    match cutScore f k box i, best with
    | some s, some (_, b) => if s < b then some (i, s) else best
    | some s, none => some (i, s)
    | none, _ => best) none
  match best with
  | some (i, _) => i
  | none => widest box

/-- Check the sign of the slope on the box; if that fails, cut the widest range in two and check
both halves, up to `d` levels deep (at most `2ᵈ` pieces). -/
def monoSplit (f : Formula) (k : ℕ) (up : Bool) : ℕ → Array (Interval ℚ) → Bool
  | 0, box => slopeSignOk f k up box
  | d + 1, box =>
    slopeSignOk f k up box ||
      (if h : cutIndex f k box < box.size then
        monoSplit f k up d (box.set (cutIndex f k box) (halves box[cutIndex f k box]).1 h) &&
          monoSplit f k up d (box.set (cutIndex f k box) (halves box[cutIndex f k box]).2 h)
      else false)

/-- `a` is below `b` when rising, above it when falling. -/
def Before (up : Bool) (a b : ℝ) : Prop := if up then a < b else b < a

lemma before_trans {up : Bool} {a b c : ℝ} (h1 : Before up a b) (h2 : Before up b c) :
    Before up a c := by
  cases up <;> simp only [Before, Bool.false_eq_true, ite_false, ite_true] at * <;> linarith

lemma before_of_signOk {up : Bool} {S : Interval ℚ} (h : signOk up S = true) {σ d : ℝ}
    (hσ : Interval.Mem σ (toR S)) (hd : 0 < d) : if up then 0 < σ * d else σ * d < 0 := by
  unfold signOk at h
  cases up
  · have h1 : σ < 0 := lt_of_le_of_lt hσ.2
      (show ((S.hi : ℚ) : ℝ) < 0 by exact_mod_cast of_decide_eq_true h)
    simp only [Bool.false_eq_true, ite_false]
    exact mul_neg_of_neg_of_pos h1 hd
  · have h1 : 0 < σ := lt_of_lt_of_le
      (show (0 : ℝ) < ((S.lo : ℚ) : ℝ) by exact_mod_cast of_decide_eq_true h) hσ.1
    simp only [ite_true]
    exact mul_pos h1 hd

lemma before_of_slopeSignOk {f : Formula} {k : ℕ} {up : Bool} {box : Array (Interval ℚ)}
    (h : slopeSignOk f k up box = true) {x0 : ℕ → ℝ} {s t : ℝ}
    (hs : InBox box (Function.update x0 k s)) (ht : InBox box (Function.update x0 k t))
    (hst : s < t) :
    Before up (eval (Function.update x0 k s) f) (eval (Function.update x0 k t) f) := by
  unfold slopeSignOk at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · split at h
    · rename_i S hS
      obtain ⟨σ, hσ, e⟩ := slope_mem hs ht f hS
      have := before_of_signOk h hσ (sub_pos.2 hst)
      cases up <;> simp only [Before, Bool.false_eq_true, ite_false, ite_true] at this ⊢ <;>
        linarith
    · exact absurd h (by simp)
  · split at h
    · rename_i I J hI hJ
      have hin : ∀ u ∈ Set.Icc s t, InBox box (Function.update x0 k u) := by
        intro u hu j hj
        by_cases hjk : j = k
        · subst hjk
          have a := hs j hj
          have b := ht j hj
          rw [Function.update_self] at a b ⊢
          exact ⟨a.1.trans hu.1, hu.2.trans b.2⟩
        · have := hs j hj
          rw [Function.update_of_ne hjk] at this ⊢
          exact this
      have hsI : s ∈ Set.Icc s t := ⟨le_rfl, hst.le⟩
      have htI : t ∈ Set.Icc s t := ⟨hst.le, le_rfl⟩
      unfold signOk at h
      cases up
      · simp only [Before, Bool.false_eq_true, ite_false]
        exact strictAntiOn_of_diff hin hI hJ (of_decide_eq_true h) hsI htI hst
      · simp only [Before, ite_true]
        exact strictMonoOn_of_diff hin hI hJ (of_decide_eq_true h) hsI htI hst
    · exact absurd h (by simp)

lemma inBox_update_self {box : Array (Interval ℚ)} {x0 : ℕ → ℝ} {k : ℕ} {s u : ℝ}
    (hs : InBox box (Function.update x0 k s)) (hk : k < box.size)
    (hu : Interval.Mem u (toR box[k])) : InBox box (Function.update x0 k u) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; rw [Function.update_self]; exact hu
  · have := hs j hj
    rw [Function.update_of_ne hjk] at this ⊢
    exact this

/-- **If the check passes, the formula strictly rises (or falls) in input `k`** between any two
points of the box that differ only in input `k`. -/
theorem before_of_monoSplit {f : Formula} {k : ℕ} {up : Bool} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, monoSplit f k up d box = true →
      ∀ {x0 : ℕ → ℝ} {s t : ℝ}, InBox box (Function.update x0 k s) →
        InBox box (Function.update x0 k t) → s < t →
        Before up (eval (Function.update x0 k s) f) (eval (Function.update x0 k t) f)
  | 0, box, h, x0, s, t, hs, ht, hst => before_of_slopeSignOk h hs ht hst
  | d + 1, box, h, x0, s, t, hs, ht, hst => by
    simp only [monoSplit, Bool.or_eq_true] at h
    rcases h with h | h
    · exact before_of_slopeSignOk h hs ht hst
    · split_ifs at h with hw
      simp only [Bool.and_eq_true] at h
      revert h hw
      generalize cutIndex f k box = i
      intro hw h
      by_cases hik : i = k
      · -- Cut in the input that moves: go through the middle when `s` and `t` are on both sides.
        subst hik
        set I := box[i]
        have hsI : Interval.Mem s (toR I) := by
          have := hs i hw; rwa [Function.update_self] at this
        have htI : Interval.Mem t (toR I) := by
          have := ht i hw; rwa [Function.update_self] at this
        set m : ℝ := (((I.lo + I.hi) / 2 : ℚ) : ℝ) with hm
        have inL : ∀ u : ℝ, Interval.Mem u (toR I) → u ≤ m →
            InBox (box.set i (halves I).1 hw) (Function.update x0 i u) := fun u hu hum =>
          inBox_set (inBox_update_self hs hw hu) hw
            (by rw [Function.update_self]; exact ⟨hu.1, hum⟩)
        have inR : ∀ u : ℝ, Interval.Mem u (toR I) → m ≤ u →
            InBox (box.set i (halves I).2 hw) (Function.update x0 i u) := fun u hu hum =>
          inBox_set (inBox_update_self hs hw hu) hw
            (by rw [Function.update_self]; exact ⟨hum, hu.2⟩)
        have hmI : Interval.Mem m (toR I) := by
          have h1 : ((I.lo : ℚ) : ℝ) ≤ I.hi := hsI.1.trans hsI.2
          have e : m = ((I.lo : ℚ) : ℝ) / 2 + ((I.hi : ℚ) : ℝ) / 2 := by
            simp only [hm]; push_cast; ring
          constructor <;> simp only [toR] <;> rw [e] <;> linarith
        rcases le_total t m with htm | hmt
        · exact before_of_monoSplit d h.1 (inL s hsI (hst.le.trans htm)) (inL t htI htm) hst
        · rcases le_total m s with hms | hsm
          · exact before_of_monoSplit d h.2 (inR s hsI hms) (inR t htI (hms.trans hst.le)) hst
          · rcases hsm.lt_or_eq with hsm | hsm
            · rcases hmt.lt_or_eq with hmt | hmt
              · exact before_trans
                  (before_of_monoSplit d h.1 (inL s hsI hsm.le) (inL m hmI le_rfl) hsm)
                  (before_of_monoSplit d h.2 (inR m hmI le_rfl) (inR t htI hmt.le) hmt)
              · rw [← hmt]
                exact before_of_monoSplit d h.1 (inL s hsI hsm.le) (inL m hmI le_rfl) hsm
            · rw [hsm]
              exact before_of_monoSplit d h.2 (inR m hmI le_rfl) (inR t htI hmt)
                (by rw [← hsm]; exact hst)
      · -- Cut in another input: both points lie in the same half.
        have hx : Interval.Mem (Function.update x0 k s i) (toR box[i]) := hs i hw
        have hsame : Function.update x0 k t i = Function.update x0 k s i := by
          rw [Function.update_of_ne hik, Function.update_of_ne hik]
        rcases mem_halves hx with hm | hm
        · exact before_of_monoSplit d h.1 (inBox_set hs hw hm)
            (inBox_set ht hw (hsame ▸ hm)) hst
        · exact before_of_monoSplit d h.2 (inBox_set hs hw hm)
            (inBox_set ht hw (hsame ▸ hm)) hst

end Formula

end Englib
