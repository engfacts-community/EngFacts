/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ExpBounds
import Englib.Core.TrigBounds
import Englib.Core.Table
import Englib.Core.Interval
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor

/-!
# Formulas with uncertain inputs

A small language of formulas: inputs, fractions, `π`, `+`, `−`, `×`, `÷`, whole powers, square
roots, `exp`, `log`, `sin` and `cos` (angles in radians), and tables read by linear
interpolation.
Each formula has an exact real value (`Formula.eval`). It also has a range
(`Formula.enclose`), computed from a range for each input. The value lies in that range for
every choice of real inputs in their ranges.

This turns any design formula into a robust check: if the enclosure lies within the limits, the
formula lies within the limits for every input value in the ranges (a strength between its low
and high value, a load between its bounds, a dimension within its tolerance).

## Main definitions

* `Formula`: the syntax.
* `Formula.eval x f`: exact real value for the inputs `x`.
* `Formula.enclose box f`: an interval, or `none` when a divisor interval contains 0, a square
  root has a negative argument, a logarithm a non-positive one, or an input is missing.
* `Formula.toR I`: the same interval seen in `ℝ`.
* `Formula.checkSplit f low high d box`: checks the limits on the whole box, and if that fails,
  cuts in two the range whose cut narrows the result most, and checks both halves, up to `d`
  times deep.

## Main statements

* `Formula.mem_enclose`: **every value lies in the enclosure**.
* `Formula.le_of_enclose`, `Formula.ge_of_enclose`: so the bounds of the enclosure bound every
  value.
* `Formula.holds_of_checkSplit`: **if every piece of a split passes, every value is within the
  limits**.

## Implementation notes

The ends are fractions, so the enclosure is computed exactly. For a square root, the ends are
fractions within `10⁻⁹` of the true roots, checked by squaring them. The enclosure can be wider
than the true range when an input appears several times (the dependency problem). A check that
fails can then be split into smaller ranges, each with its own certificate. For `sin` and `cos`,
the value at the centre of the range is computed to about `10⁻¹⁹` (`Englib.Core.TrigBounds`) and
the half width of the range is added: the range is tight for narrow angles only.

## Tags

interval arithmetic, robust design, tolerance, uncertainty, formula
-/

namespace Englib

/-- Formulas over numbered inputs. -/
inductive Formula where
  /-- Input number `i`. -/
  | var (i : ℕ)
  /-- A rational constant. -/
  | const (q : ℚ)
  /-- Sum. -/
  | add (a b : Formula)
  /-- Difference. -/
  | sub (a b : Formula)
  /-- Product. -/
  | mul (a b : Formula)
  /-- Quotient. -/
  | div (a b : Formula)
  /-- Opposite. -/
  | neg (a : Formula)
  /-- Whole power. -/
  | pow (a : Formula) (n : ℕ)
  /-- Square root. -/
  | sqrt (a : Formula)
  /-- Exponential `eˣ`. -/
  | exp (a : Formula)
  /-- Natural logarithm. -/
  | log (a : Formula)
  /-- The number `π`. -/
  | pi
  /-- Sine (radians). -/
  | sin (a : Formula)
  /-- Cosine (radians). -/
  | cos (a : Formula)
  /-- A table of points `(x, y)` read at `a` by linear interpolation. -/
  | table (a : Formula) (pts : List (ℚ × ℚ))
  deriving Repr, Inhabited

namespace Formula

/-- Exact real value of a formula for the inputs `x`. -/
noncomputable def eval (x : ℕ → ℝ) : Formula → ℝ
  | var i => x i
  | const q => q
  | add a b => eval x a + eval x b
  | sub a b => eval x a - eval x b
  | mul a b => eval x a * eval x b
  | div a b => eval x a / eval x b
  | neg a => -eval x a
  | pow a n => eval x a ^ n
  | sqrt a => Real.sqrt (eval x a)
  | exp a => Real.exp (eval x a)
  | log a => Real.log (eval x a)
  | pi => Real.pi
  | sin a => Real.sin (eval x a)
  | cos a => Real.cos (eval x a)
  | table a pts => Table.interp pts (eval x a)

/-- A rational interval seen in `ℝ`. -/
def toR (I : Interval ℚ) : Interval ℝ := ⟨I.lo, I.hi⟩

/-- A rational number at most `√a` (`10⁻⁹` below, for `a ≥ 0`). -/
def sqrtLo (a : ℚ) : ℚ := (Nat.sqrt ⌊a * 10 ^ 18⌋.toNat : ℚ) / 10 ^ 9

/-- A rational number at least `√b` (`10⁻⁹` above). -/
def sqrtHi (b : ℚ) : ℚ := (Nat.sqrt ⌈b * 10 ^ 18⌉.toNat + 1 : ℚ) / 10 ^ 9

/-- Interval of a square root, checked by squaring the ends. -/
def sqrtI (I : Interval ℚ) : Option (Interval ℚ) :=
  if 0 ≤ I.lo ∧ 0 ≤ sqrtLo I.lo ∧ sqrtLo I.lo ^ 2 ≤ I.lo ∧ 0 ≤ sqrtHi I.hi ∧
      I.hi ≤ sqrtHi I.hi ^ 2 then some ⟨sqrtLo I.lo, sqrtHi I.hi⟩
  else none

/-- Interval of a power, by repeated products. -/
def powI (I : Interval ℚ) : ℕ → Interval ℚ
  | 0 => Interval.const 1
  | n + 1 => Interval.mul (powI I n) I

/-- Interval of a quotient: needs a divisor interval that lies on one side of 0. -/
def divI (I J : Interval ℚ) : Option (Interval ℚ) :=
  if 0 < J.lo then some (Interval.div I J)
  else if J.hi < 0 then some (Interval.neg (Interval.div I (Interval.neg J)))
  else none

/-- Interval of an exponential (`exp` grows, so the ends give the bounds). -/
def expI (I : Interval ℚ) : Interval ℚ := ⟨ExpBounds.expLo I.lo, ExpBounds.expHi I.hi⟩

/-- A fraction near `log q`, found in floating point (a guess; it is checked afterwards). -/
def logGuess (q : ℚ) (shift : Float) : ℚ :=
  let f := Float.log (Float.ofInt q.num / Float.ofNat q.den) + shift
  ((f * 1e12).floor.toInt64.toInt : ℚ) / 10 ^ 12

/-- Interval of a logarithm, for a positive interval. The ends are guessed in floating point and
checked with `ExpBounds`. -/
def logI (I : Interval ℚ) : Option (Interval ℚ) :=
  if 0 < I.lo ∧ ExpBounds.expHi (logGuess I.lo (-1e-9)) ≤ I.lo ∧
      I.hi ≤ ExpBounds.expLo (logGuess I.hi 1e-9 + 1 / 10 ^ 12) then
    some ⟨logGuess I.lo (-1e-9), logGuess I.hi 1e-9 + 1 / 10 ^ 12⟩
  else none

/-- Centre of an interval, rounded down to 20 decimals (to keep the fractions small). -/
def center (I : Interval ℚ) : ℚ := ⌊(I.lo + I.hi) / 2 * 10 ^ 20⌋ / 10 ^ 20

/-- The interval `value ± (error + e)`, cut to `[−1, 1]` (`p` is the value and its error). -/
def trigAt (p : ℚ × ℚ) (e : ℚ) : Interval ℚ := ⟨max (-1) (p.1 - (p.2 + e)), min 1 (p.1 + (p.2 + e))⟩

/-- Interval of `sin` or `cos`: the value at the centre, its error, plus the distance to the
ends (both functions change by at most the change of the angle), cut to `[−1, 1]`. -/
def trigI (approx : ℚ → ℚ × ℚ) (I : Interval ℚ) : Interval ℚ :=
  trigAt (approx (center I)) (max (I.hi - center I) (center I - I.lo))

/-- Interval of a table read on `I`: needs sorted points that cover `I` (no reading outside the
table). -/
def tableI (pts : List (ℚ × ℚ)) (I : Interval ℚ) : Option (Interval ℚ) :=
  if Table.Sorted pts ∧ Table.covers pts I.lo I.hi = true then
    some ⟨Table.rangeLo pts I.lo I.hi, Table.rangeHi pts I.lo I.hi⟩
  else none

/-- Interval enclosure of a formula, from one interval per input. -/
def enclose (box : Array (Interval ℚ)) : Formula → Option (Interval ℚ)
  | var i => box[i]?
  | const q => some (Interval.const q)
  | add a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.add I J)
    | _, _ => none
  | sub a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.sub I J)
    | _, _ => none
  | mul a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.mul I J)
    | _, _ => none
  | div a b =>
    match enclose box a, enclose box b with
    | some I, some J => divI I J
    | _, _ => none
  | neg a =>
    match enclose box a with
    | some I => some (Interval.neg I)
    | none => none
  | pow a n =>
    match enclose box a with
    | some I => some (powI I n)
    | none => none
  | sqrt a =>
    match enclose box a with
    | some I => sqrtI I
    | none => none
  | exp a =>
    match enclose box a with
    | some I => some (expI I)
    | none => none
  | log a =>
    match enclose box a with
    | some I => logI I
    | none => none
  | pi => some ⟨TrigBounds.piLo, TrigBounds.piHi⟩
  | sin a =>
    match enclose box a with
    | some I => some (trigI TrigBounds.sinApprox I)
    | none => none
  | cos a =>
    match enclose box a with
    | some I => some (trigI TrigBounds.cosApprox I)
    | none => none
  | table a pts =>
    match enclose box a with
    | some I => tableI pts I
    | none => none

/-- The inputs `x` lie in the box. -/
def InBox (box : Array (Interval ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ i (h : i < box.size), Interval.Mem (x i) (toR box[i])

lemma toR_add (I J : Interval ℚ) : toR (Interval.add I J) = Interval.add (toR I) (toR J) := by
  simp [toR, Interval.add]

lemma toR_sub (I J : Interval ℚ) : toR (Interval.sub I J) = Interval.sub (toR I) (toR J) := by
  simp [toR, Interval.sub]

lemma toR_neg (I : Interval ℚ) : toR (Interval.neg I) = Interval.neg (toR I) := by
  simp [toR, Interval.neg]

lemma toR_mul (I J : Interval ℚ) : toR (Interval.mul I J) = Interval.mul (toR I) (toR J) := by
  simp [toR, Interval.mul]

lemma toR_div (I J : Interval ℚ) : toR (Interval.div I J) = Interval.div (toR I) (toR J) := by
  simp [toR, Interval.div, Interval.mul, Interval.inv]

lemma toR_const (q : ℚ) : toR (Interval.const q) = Interval.const (q : ℝ) := by
  simp [toR, Interval.const]

/-- Powers stay in the power interval. -/
lemma mem_powI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) (n : ℕ) :
    Interval.Mem (y ^ n) (toR (powI I n)) := by
  induction n with
  | zero =>
    rw [pow_zero, powI, toR_const, Rat.cast_one]
    exact Interval.mem_const 1
  | succ n ih => rw [pow_succ, powI, toR_mul]; exact Interval.mem_mul ih hy

/-- Quotients stay in the quotient interval. -/
lemma mem_divI {x y : ℝ} {I J K : Interval ℚ} (hx : Interval.Mem x (toR I))
    (hy : Interval.Mem y (toR J)) (h : divI I J = some K) : Interval.Mem (x / y) (toR K) := by
  unfold divI at h
  split_ifs at h with h1 h2
  · cases h
    rw [toR_div]
    exact Interval.mem_div (by change (0 : ℝ) < (J.lo : ℝ); exact_mod_cast h1) hx hy
  · cases h
    rw [toR_neg, toR_div, toR_neg]
    have hn : Interval.Mem (-y) (Interval.neg (toR J)) := Interval.mem_neg hy
    have hpos : (0 : ℝ) < (Interval.neg (toR J)).lo := by
      change (0 : ℝ) < -(J.hi : ℝ)
      have : (J.hi : ℝ) < 0 := by exact_mod_cast h2
      linarith
    have := Interval.mem_neg (Interval.mem_div hpos hx hn)
    rwa [div_neg, neg_neg] at this

/-- Square roots stay in the square root interval. -/
lemma mem_sqrtI {y : ℝ} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : sqrtI I = some K) : Interval.Mem (Real.sqrt y) (toR K) := by
  unfold sqrtI at h
  split_ifs at h with hc
  cases h
  obtain ⟨h0, hl0, hl, hh0, hh⟩ := hc
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hhi : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  have hy0 : (0 : ℝ) ≤ y := le_trans (by exact_mod_cast h0) hlo
  constructor
  · change ((sqrtLo I.lo : ℚ) : ℝ) ≤ Real.sqrt y
    rw [Real.le_sqrt (by exact_mod_cast hl0) hy0]
    exact le_trans (by exact_mod_cast hl) hlo
  · change Real.sqrt y ≤ ((sqrtHi I.hi : ℚ) : ℝ)
    rw [Real.sqrt_le_left (by exact_mod_cast hh0)]
    exact le_trans hhi (by exact_mod_cast hh)

/-- Exponentials stay in the exponential interval. -/
lemma mem_expI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem (Real.exp y) (toR (expI I)) :=
  ⟨(ExpBounds.expLo_le I.lo).trans (Real.exp_le_exp.2 hy.1),
    (Real.exp_le_exp.2 hy.2).trans (ExpBounds.le_expHi I.hi)⟩

/-- Logarithms stay in the logarithm interval. -/
lemma mem_logI {y : ℝ} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : logI I = some K) : Interval.Mem (Real.log y) (toR K) := by
  unfold logI at h
  split_ifs at h with hc
  cases h
  obtain ⟨h0, hl, hh⟩ := hc
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hpos : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast h0
  have hle : ((I.lo : ℚ) : ℝ) ≤ ((I.hi : ℚ) : ℝ) := hlo.trans hy.2
  have hhi0 : 0 < I.hi := h0.trans_le (by exact_mod_cast hle)
  constructor
  · exact (ExpBounds.le_log h0 hl).trans (Real.log_le_log hpos hlo)
  · exact (Real.log_le_log (hpos.trans_le hlo) hy.2).trans (ExpBounds.log_le hhi0 hh)

/-- Sines and cosines stay in their interval: `g` is `sin` or `cos`, which change by at most the
change of the angle and stay in `[−1, 1]`. -/
lemma mem_trigI {g : ℝ → ℝ} (hL : ∀ a b, |g a - g b| ≤ |a - b|) (h1 : ∀ a, |g a| ≤ 1)
    {approx : ℚ → ℚ × ℚ} (hA : ∀ c : ℚ, |g c - (approx c).1| ≤ (approx c).2)
    {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem (g y) (toR (trigI approx I)) := by
  set c := center I
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hhi : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  have hr : |y - c| ≤ ((max (I.hi - c) (c - I.lo) : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor
    · have := le_max_right ((I.hi : ℝ) - c) ((c : ℝ) - I.lo)
      linarith
    · have := le_max_left ((I.hi : ℝ) - c) ((c : ℝ) - I.lo)
      linarith
  have hd : |g y - (approx c).1| ≤ (((approx c).2 + max (I.hi - c) (c - I.lo) : ℚ) : ℝ) := by
    calc |g y - (approx c).1| ≤ |g y - g c| + |g c - (approx c).1| := abs_sub_le _ _ _
      _ ≤ |y - c| + (approx c).2 := add_le_add (hL _ _) (hA c)
      _ ≤ _ := by push_cast at hr ⊢; linarith
  have hg := abs_le.1 (h1 y)
  have hd' := abs_le.1 hd
  constructor
  · change (((max (-1) ((approx c).1 - ((approx c).2 + max (I.hi - c) (c - I.lo)))) : ℚ) : ℝ)
      ≤ g y
    push_cast at hd' ⊢
    exact max_le (by linarith) (by linarith)
  · change g y ≤ (((min 1 ((approx c).1 + ((approx c).2 + max (I.hi - c) (c - I.lo)))) : ℚ) : ℝ)
    push_cast at hd' ⊢
    exact le_min (by linarith) (by linarith)

/-- The points of a table that passes `tableI` are sorted. -/
lemma sorted_of_tableI {pts : List (ℚ × ℚ)} {I K : Interval ℚ} (h : tableI pts I = some K) :
    Table.Sorted pts := by
  unfold tableI at h
  split_ifs at h with hc
  exact hc.1

/-- Table values stay in the table interval. -/
lemma mem_tableI {y : ℝ} {pts : List (ℚ × ℚ)} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : tableI pts I = some K) : Interval.Mem (Table.interp pts y) (toR K) := by
  unfold tableI at h
  split_ifs at h with hc
  cases h
  constructor
  · change ((Table.rangeLo pts I.lo I.hi : ℚ) : ℝ) ≤ _
    rw [Table.cast_rangeLo]
    exact Table.rangeLo_le hc.1 hy.1 hy.2
  · change _ ≤ ((Table.rangeHi pts I.lo I.hi : ℚ) : ℝ)
    rw [Table.cast_rangeHi]
    exact Table.le_rangeHi hc.1 hy.1 hy.2

/-- **Every value lies in the enclosure.** -/
theorem mem_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box f = some I → Interval.Mem (eval x f) (toR I)
  | var i, I, h => by
    simp only [enclose] at h
    rcases Array.getElem?_eq_some_iff.mp h with ⟨hi, rfl⟩
    exact hx i hi
  | const q, I, h => by
    simp only [enclose, Option.some.injEq] at h
    subst h
    rw [toR_const]
    exact Interval.mem_const _
  | add a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_add]
    exact Interval.mem_add (mem_enclose hx a ha) (mem_enclose hx b hb)
  | sub a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_sub]
    exact Interval.mem_sub (mem_enclose hx a ha) (mem_enclose hx b hb)
  | mul a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_mul]
    exact Interval.mem_mul (mem_enclose hx a ha) (mem_enclose hx b hb)
  | div a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact mem_divI (mem_enclose hx a ha) (mem_enclose hx b hb) h
  | neg a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_neg]
    exact Interval.mem_neg (mem_enclose hx a ha)
  | pow a n, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_powI (mem_enclose hx a ha) n
  | sqrt a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_sqrtI (mem_enclose hx a ha) h
  | exp a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_expI (mem_enclose hx a ha)
  | log a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_logI (mem_enclose hx a ha) h
  | pi, I, h => by
    simp only [enclose, Option.some.injEq] at h
    subst h
    exact ⟨TrigBounds.piLo_lt.le, TrigBounds.lt_piHi.le⟩
  | sin a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_trigI Real.abs_sin_sub_sin_le Real.abs_sin_le_one TrigBounds.abs_sin_sub_le
      (mem_enclose hx a ha)
  | cos a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_trigI Real.abs_cos_sub_cos_le Real.abs_cos_le_one TrigBounds.abs_cos_sub_le
      (mem_enclose hx a ha)
  | table a pts, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_tableI (mem_enclose hx a ha) h

/-- **The upper end of the enclosure bounds every value.** -/
theorem le_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : I.hi ≤ c) : eval x f ≤ c :=
  (mem_enclose hx f h).2.trans (by simp only [toR]; exact_mod_cast hc)

/-- The lower end of the enclosure bounds every value from below. -/
theorem ge_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : c ≤ I.lo) : (c : ℝ) ≤ eval x f :=
  (by exact_mod_cast hc : (c : ℝ) ≤ I.lo).trans (mem_enclose hx f h).1

/-- The value `v` is within the limits (`none` means no limit). -/
def Holds (low high : Option ℚ) (v : ℝ) : Prop := (∀ l ∈ low, (l : ℝ) ≤ v) ∧ ∀ u ∈ high, v ≤ u

/-- The range `I` is within the limits. -/
def Within (low high : Option ℚ) (I : Interval ℚ) : Prop :=
  (∀ l ∈ low, l ≤ I.lo) ∧ ∀ u ∈ high, I.hi ≤ u

instance (low high : Option ℚ) (I : Interval ℚ) : Decidable (Within low high I) := by
  unfold Within
  infer_instance

/-- The range of `f` on the box is within the limits. -/
def encloseOk (f : Formula) (low high : Option ℚ) (box : Array (Interval ℚ)) : Bool :=
  match enclose box f with
  | some I => decide (Within low high I)
  | none => false

/-- The two halves of a range. -/
def halves (I : Interval ℚ) : Interval ℚ × Interval ℚ :=
  (⟨I.lo, (I.lo + I.hi) / 2⟩, ⟨(I.lo + I.hi) / 2, I.hi⟩)

/-- The input with the widest range (a choice only; any choice is correct). -/
def widest (box : Array (Interval ℚ)) : ℕ :=
  ((List.range box.size).foldl (fun (best : ℕ × ℚ) i =>
    let w := (box.getD i ⟨0, 0⟩).hi - (box.getD i ⟨0, 0⟩).lo
    if best.2 < w then (i, w) else best) (0, -1)).1

/-- Width of the range of `f` on a box (`none` when there is no range). -/
def widthOn (f : Formula) (box : Array (Interval ℚ)) : Option ℚ :=
  (enclose box f).map fun I => I.hi - I.lo

/-- Score of cutting input `i` in two: the larger width of the formula range on the two halves
(`none` when the input range is a single value or a half has no range). -/
def splitScore (f : Formula) (box : Array (Interval ℚ)) (i : ℕ) : Option ℚ :=
  match box[i]? with
  | some I =>
    if I.lo < I.hi then
      match widthOn f (box.set! i (halves I).1), widthOn f (box.set! i (halves I).2) with
      | some a, some b => some (max a b)
      | _, _ => none
    else none
  | none => none

/-- The input to cut: the one whose cut narrows the formula range most (the widest range when no
cut gives a range). Any choice is sound; this one keeps the number of pieces small. -/
def splitIndex (f : Formula) (box : Array (Interval ℚ)) : ℕ :=
  let best := (List.range box.size).foldl (fun (best : Option (ℕ × ℚ)) i =>
    match splitScore f box i, best with
    | some s, some (_, b) => if s < b then some (i, s) else best
    | some s, none => some (i, s)
    | none, _ => best) none
  match best with
  | some (i, _) => i
  | none => widest box

/-- Check the limits on the box; if that fails, split the best range and check both halves,
up to `d` levels deep (at most `2ᵈ` pieces). -/
def checkSplit (f : Formula) (low high : Option ℚ) : ℕ → Array (Interval ℚ) → Bool
  | 0, box => encloseOk f low high box
  | d + 1, box =>
    encloseOk f low high box ||
      (if h : splitIndex f box < box.size then
        checkSplit f low high d (box.set (splitIndex f box) (halves box[splitIndex f box]).1 h) &&
          checkSplit f low high d (box.set (splitIndex f box) (halves box[splitIndex f box]).2 h)
      else false)

/-- A box check that passes bounds every value in the box. -/
theorem holds_of_encloseOk {f : Formula} {low high : Option ℚ} {box : Array (Interval ℚ)}
    (h : encloseOk f low high box = true) {x : ℕ → ℝ} (hx : InBox box x) :
    Holds low high (eval x f) := by
  unfold encloseOk at h
  split at h
  · rename_i I hI
    have hw := of_decide_eq_true h
    exact ⟨fun l hl => ge_of_enclose hx hI (hw.1 l hl), fun u hu => le_of_enclose hx hI (hw.2 u hu)⟩
  · exact absurd h (by simp)

/-- Changing one range to a range that still holds `x i` keeps `x` in the box. -/
lemma inBox_set {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {i : ℕ}
    (hi : i < box.size) {J : Interval ℚ} (hJ : Interval.Mem (x i) (toR J)) :
    InBox (box.set i J hi) x := by
  intro j hj
  rw [Array.getElem_set]
  split_ifs with hij
  · subst hij
    exact hJ
  · exact hx j (by simpa using hj)

/-- Each value of a range lies in one of its halves. -/
lemma mem_halves {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem y (toR (halves I).1) ∨ Interval.Mem y (toR (halves I).2) := by
  rcases le_total y (((I.lo + I.hi) / 2 : ℚ) : ℝ) with h | h
  · exact Or.inl ⟨hy.1, h⟩
  · exact Or.inr ⟨h, hy.2⟩

/-- **If every piece of a split passes, every value in the box is within the limits.** -/
theorem holds_of_checkSplit {f : Formula} {low high : Option ℚ} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, checkSplit f low high d box = true →
      ∀ {x : ℕ → ℝ}, InBox box x → Holds low high (eval x f)
  | 0, box, h, x, hx => holds_of_encloseOk h hx
  | d + 1, box, h, x, hx => by
    simp only [checkSplit, Bool.or_eq_true] at h
    rcases h with h | h
    · exact holds_of_encloseOk h hx
    · split_ifs at h with hw
      · simp only [Bool.and_eq_true] at h
        rcases mem_halves (hx _ hw) with hm | hm
        · exact holds_of_checkSplit d h.1 (inBox_set hx hw hm)
        · exact holds_of_checkSplit d h.2 (inBox_set hx hw hm)

end Formula

end Englib
