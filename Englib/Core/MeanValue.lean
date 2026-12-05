/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Slope

/-!
# Tighter ranges from slopes (the mean-value form)

`Formula.enclose` computes a range for a formula step by step. When an input appears twice, the
two copies are treated as if they could differ, and the range is too wide: `x − x` on `[0, 1]`
gets `[−1, 1]`. Cutting the inputs into pieces helps, but slowly: halving the pieces only halves
the excess.

The mean-value form works differently. It takes the value at the centre of the box and adds, for
each input, its slope range times how far that input can move from the centre:

  `f(x) ∈ f(c) + Σₖ Sₖ · (Xₖ − cₖ)`.

For `x − x` the slope is exactly `0`, so the range is exactly `{0}`. In general, on small pieces
the excess shrinks with the square of the piece size, so far fewer pieces are needed.

## Main definitions

* `Formula.mvEnclose box f`: the mean-value range.
* `Formula.encloseBest box f`: the overlap of the usual range and the mean-value range.
* `Formula.checkSplitMV`: the splitting check of `Formula.checkSplit`, with the best range.

## Main statements

* `Formula.mem_mvEnclose`: **every value of the formula on the box lies in the mean-value range**.
* `Formula.holds_of_checkSplitMV`: **if the check passes, every value in the box is within the
  limits**.

## Tags

interval arithmetic, mean value theorem, centred form, dependency problem
-/

namespace Englib

namespace Formula

/-- The middle of a range. -/
def mid (I : Interval ℚ) : ℚ := (I.lo + I.hi) / 2

/-- The box shrunk to its centre point. -/
def centreBox (box : Array (Interval ℚ)) : Array (Interval ℚ) :=
  box.map fun I => Interval.const (mid I)

/-- The sum, over the first `m` inputs, of slope range times (range − centre). -/
def mvSum (box : Array (Interval ℚ)) (f : Formula) : ℕ → Option (Interval ℚ)
  | 0 => some (Interval.const 0)
  | m + 1 =>
    match mvSum box f m, slope box m f, box[m]? with
    | some A, some S, some I =>
      some (Interval.add A (Interval.mul S (Interval.sub I (Interval.const (mid I)))))
    | _, _, _ => none

/-- **The mean-value range**: the range at the centre plus `Σₖ Sₖ · (Xₖ − cₖ)`. -/
def mvEnclose (box : Array (Interval ℚ)) (f : Formula) : Option (Interval ℚ) :=
  match enclose (centreBox box) f, mvSum box f box.size with
  | some F0, some A => some (Interval.add F0 A)
  | _, _ => none

/-- The best range: the usual one, cut down by the mean-value one when it exists. -/
def encloseBest (box : Array (Interval ℚ)) (f : Formula) : Option (Interval ℚ) :=
  match enclose box f with
  | none => none
  | some I =>
    match mvEnclose box f with
    | some J => some (meet I J)
    | none => some I

/-- The point that agrees with `x` on the first `m` inputs and with `c` on the others. -/
noncomputable def mixN (x c : ℕ → ℝ) (m : ℕ) : ℕ → ℝ := fun j => if j < m then x j else c j

lemma mixN_succ (x c : ℕ → ℝ) (m : ℕ) :
    mixN x c (m + 1) = Function.update (mixN x c m) m (x m) := by
  funext j
  by_cases hj : j = m
  · subst hj; simp [mixN]
  · rw [Function.update_of_ne hj]
    simp only [mixN]
    split_ifs <;> first | rfl | omega

lemma mixN_self (x c : ℕ → ℝ) (m : ℕ) :
    mixN x c m = Function.update (mixN x c m) m (c m) := by
  funext j
  by_cases hj : j = m
  · subst hj; simp [mixN]
  · rw [Function.update_of_ne hj]

lemma inBox_mixN {box : Array (Interval ℚ)} {x c : ℕ → ℝ} (hx : InBox box x) (hc : InBox box c)
    (m : ℕ) : InBox box (mixN x c m) := by
  intro j hj
  simp only [mixN]
  split_ifs
  exacts [hx j hj, hc j hj]

/-- The centre of the box, and `x` outside it. -/
noncomputable def centreOf (box : Array (Interval ℚ)) (x : ℕ → ℝ) : ℕ → ℝ := fun j =>
  if h : j < box.size then ((mid box[j] : ℚ) : ℝ) else x j

lemma centre_inBox {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    InBox box (centreOf box x) := by
  intro j hj
  have h := hx j hj
  have h1 : ((box[j].lo : ℚ) : ℝ) ≤ box[j].hi := h.1.trans h.2
  simp only [centreOf, hj, dite_true, mid]
  constructor <;> simp only [toR] <;> push_cast <;> linarith

lemma centre_inCentreBox {box : Array (Interval ℚ)} (x : ℕ → ℝ) :
    InBox (centreBox box) (centreOf box x) := by
  intro j hj
  have hj' : j < box.size := by simpa [centreBox] using hj
  simp only [centreOf, hj', dite_true, centreBox, Array.getElem_map]
  exact ⟨by simp [toR, Interval.const], by simp [toR, Interval.const]⟩

/-- Each input of the sum has a slope range. -/
lemma slope_isSome_of_mvSum {box : Array (Interval ℚ)} {f : Formula} :
    ∀ m {A : Interval ℚ}, mvSum box f m = some A → ∀ j < m, (slope box j f).isSome
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, A, h, j, hj => by
    simp only [mvSum] at h
    cases h1 : mvSum box f m <;> cases h2 : slope box m f <;> cases h3 : box[m]? <;>
      rw [h1, h2, h3] at h <;> simp only [reduceCtorEq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact slope_isSome_of_mvSum m h1 j hj
    · simp [h2]

/-- The sum of slope times (input − centre) lies in `mvSum`. -/
lemma mem_mvSum {box : Array (Interval ℚ)} {f : Formula} {x : ℕ → ℝ} (hx : InBox box x)
    {σ : ℕ → ℝ}
    (hσ : ∀ j < box.size, ∀ S, slope box j f = some S → Interval.Mem (σ j) (toR S)) :
    ∀ m {A : Interval ℚ}, mvSum box f m = some A →
      Interval.Mem (∑ j ∈ Finset.range m, σ j * (x j - centreOf box x j)) (toR A)
  | 0, A, h => by
    simp only [mvSum, Option.some.injEq] at h
    subst h
    simpa [toR_const] using Interval.mem_const (0 : ℝ)
  | m + 1, A, h => by
    simp only [mvSum] at h
    cases h1 : mvSum box f m <;> cases h2 : slope box m f <;> cases h3 : box[m]? <;>
      rw [h1, h2, h3] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    rename_i A0 S I
    subst h
    obtain ⟨hm, hI⟩ := Array.getElem?_eq_some_iff.1 h3
    have hc : centreOf box x m = ((mid I : ℚ) : ℝ) := by simp [centreOf, hm, hI]
    rw [Finset.sum_range_succ, toR_add, toR_mul, toR_sub, toR_const]
    refine Interval.mem_add (mem_mvSum hx hσ m h1) (Interval.mem_mul (hσ m hm S h2) ?_)
    rw [hc]
    refine Interval.mem_sub ?_ (Interval.mem_const _)
    have := hx m hm
    rwa [hI] at this

/-- **Every value of the formula on the box lies in the mean-value range.** -/
theorem mem_mvEnclose {box : Array (Interval ℚ)} {f : Formula} {I : Interval ℚ}
    (h : mvEnclose box f = some I) {x : ℕ → ℝ} (hx : InBox box x) :
    Interval.Mem (eval x f) (toR I) := by
  unfold mvEnclose at h
  split at h
  · rename_i F0 A hF hA
    simp only [Option.some.injEq] at h
    subst h
    set N := box.size
    set c := centreOf box x
    have hc := centre_inBox hx
    have hsome := slope_isSome_of_mvSum N hA
    -- One input at a time: from `c` to `x`, input `j` moves by `σⱼ (xⱼ − cⱼ)`.
    have hstep : ∀ j, ∃ σj : ℝ, j < N → (∀ S, slope box j f = some S →
        Interval.Mem σj (toR S)) ∧
        eval (mixN x c (j + 1)) f - eval (mixN x c j) f = σj * (x j - c j) := by
      intro j
      by_cases hj : j < N
      · obtain ⟨S0, hS0⟩ := Option.isSome_iff_exists.1 (hsome j hj)
        have hs : InBox box (Function.update (mixN x c j) j (c j)) := by
          rw [← mixN_self]; exact inBox_mixN hx hc j
        have ht : InBox box (Function.update (mixN x c j) j (x j)) := by
          rw [← mixN_succ]; exact inBox_mixN hx hc (j + 1)
        obtain ⟨σj, hσj, e⟩ := slope_mem hs ht f hS0
        refine ⟨σj, fun _ => ⟨fun S hS => ?_, ?_⟩⟩
        · rw [hS0] at hS; cases hS; exact hσj
        · rw [mixN_succ, ← e]
          congr 1
          rw [← mixN_self]
      · exact ⟨0, fun h => absurd h hj⟩
    choose σ hσ' using hstep
    have hσ : ∀ j < N, ∀ S, slope box j f = some S → Interval.Mem (σ j) (toR S) :=
      fun j hj => (hσ' j hj).1
    have hσe : ∀ j < N, eval (mixN x c (j + 1)) f - eval (mixN x c j) f = σ j * (x j - c j) :=
      fun j hj => (hσ' j hj).2
    have hx_eq : mixN x c N = x := by
      funext j
      simp only [mixN]
      split_ifs with hj
      · rfl
      · simp only [c, centreOf]
        exact dite_eq_right_of_eq_false (eq_false (show ¬ j < box.size from hj))
    have h0 : mixN x c 0 = c := by funext j; simp [mixN]
    have tele : eval (mixN x c N) f - eval (mixN x c 0) f =
        ∑ j ∈ Finset.range N, σ j * (x j - c j) := by
      rw [← Finset.sum_range_sub (fun m => eval (mixN x c m) f)]
      exact Finset.sum_congr rfl fun j hj => hσe j (Finset.mem_range.1 hj)
    rw [hx_eq, h0] at tele
    have hF := mem_enclose (centre_inCentreBox x) f hF
    have hA' := mem_mvSum hx hσ N hA
    rw [toR_add]
    have e : eval x f = eval c f + ∑ j ∈ Finset.range N, σ j * (x j - c j) := by linarith
    rw [e]
    exact Interval.mem_add hF hA'
  · exact absurd h (by simp)

/-- **Every value of the formula on the box lies in the best range.** -/
theorem mem_encloseBest {box : Array (Interval ℚ)} {f : Formula} {I : Interval ℚ}
    (h : encloseBest box f = some I) {x : ℕ → ℝ} (hx : InBox box x) :
    Interval.Mem (eval x f) (toR I) := by
  unfold encloseBest at h
  cases h1 : enclose box f <;> rw [h1] at h <;> simp only [reduceCtorEq] at h
  rename_i I0
  cases h2 : mvEnclose box f <;> rw [h2] at h <;> simp only [Option.some.injEq] at h <;> subst h
  · exact mem_enclose hx f h1
  · exact mem_meet (mem_enclose hx f h1) (mem_mvEnclose h2 hx)

/-- The range of `f` on the box is within the limits: first with the usual range (fast), then
with the best range. -/
def encloseOkMV (f : Formula) (low high : Option ℚ) (box : Array (Interval ℚ)) : Bool :=
  encloseOk f low high box ||
    match encloseBest box f with
    | some I => decide (Within low high I)
    | none => false

/-- A box check that passes bounds every value in the box. -/
theorem holds_of_encloseOkMV {f : Formula} {low high : Option ℚ} {box : Array (Interval ℚ)}
    (h : encloseOkMV f low high box = true) {x : ℕ → ℝ} (hx : InBox box x) :
    Holds low high (eval x f) := by
  unfold encloseOkMV at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact holds_of_encloseOk h hx
  · split at h
    · rename_i I hI
      have hw := of_decide_eq_true h
      have hm := mem_encloseBest hI hx
      refine ⟨fun l hl => ?_, fun u hu => ?_⟩
      · exact (show ((l : ℚ) : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hw.1 l hl).trans hm.1
      · exact hm.2.trans (show ((I.hi : ℚ) : ℝ) ≤ (u : ℝ) by exact_mod_cast hw.2 u hu)
    · exact absurd h (by simp)

/-- `checkSplit` with the best range on each piece. -/
def checkSplitMV (f : Formula) (low high : Option ℚ) : ℕ → Array (Interval ℚ) → Bool
  | 0, box => encloseOkMV f low high box
  | d + 1, box =>
    encloseOkMV f low high box ||
      (if h : splitIndex f box < box.size then
        checkSplitMV f low high d (box.set (splitIndex f box) (halves box[splitIndex f box]).1 h) &&
          checkSplitMV f low high d
            (box.set (splitIndex f box) (halves box[splitIndex f box]).2 h)
      else false)

/-- **If the check passes, every value in the box is within the limits.** -/
theorem holds_of_checkSplitMV {f : Formula} {low high : Option ℚ} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, checkSplitMV f low high d box = true →
      ∀ {x : ℕ → ℝ}, InBox box x → Holds low high (eval x f)
  | 0, box, h, x, hx => holds_of_encloseOkMV h hx
  | d + 1, box, h, x, hx => by
    simp only [checkSplitMV, Bool.or_eq_true] at h
    rcases h with h | h
    · exact holds_of_encloseOkMV h hx
    · split_ifs at h with hw
      · simp only [Bool.and_eq_true] at h
        rcases mem_halves (hx _ hw) with hm | hm
        · exact holds_of_checkSplitMV d h.1 (inBox_set hx hw hm)
        · exact holds_of_checkSplitMV d h.2 (inBox_set hx hw hm)

end Formula

end Englib
