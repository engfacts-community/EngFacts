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
  | table2 _ _ _ => none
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
  | table2 a b rows, S, h => by simp [slope] at h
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

end Formula

end Englib
