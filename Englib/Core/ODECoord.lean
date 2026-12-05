/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ODECheck
import Englib.Core.ODEEuclid

/-!
# Trajectories in new coordinates

A system that swings (a spring, a control loop with overshoot) only shows that it settles when
its state is seen in the right coordinates: for a damped spring, coordinates in which the motion
is a turning that slowly shrinks. The solver names these coordinates with two matrices: `P` turns
new coordinates `w` into the state `x = P w`, and `Q` turns the state into new coordinates
`w = Q x`. The checker proves `P Q = I` with exact fractions, so it does not trust them.

In the new coordinates the system is `w' = G(t, w)` with `G(t, w) = Q F(t, P w)`. The checker
builds `G` as formulas (`Gs`), proves that `w = Q x` solves it whenever `x` solves the original
system (`solves`), and checks the trajectory there with lengths measured by Pythagoras
(`Englib.Core.ODEEuclid`).

## Main definitions

* `Formula.subst`: a formula with each input replaced by a formula.
* `ODECoord.IsInv P Q`: `P Q = I`.
* `ODECoord.Gs P Q fs`: the right-hand sides in the new coordinates.
* `ODECoord.RateOkE`: the rate check for lengths measured by Pythagoras.

## Main statements

* `Formula.eval_subst`: **substituting then evaluating is evaluating at the substituted values**.
* `ODECoord.solves`: **if `x` solves the system, `Q x` solves the system in the new coordinates**.
* `ODECoord.rateE_le`: **what the rate check gives**.

## Tags

ordinary differential equation, change of coordinates, damped oscillator, logarithmic norm
-/

open Set

namespace Englib

namespace Formula

/-- A formula with each input `j` replaced by the formula `σ j`. -/
def subst (σ : ℕ → Formula) : Formula → Formula
  | var i => σ i
  | const q => const q
  | add a b => add (subst σ a) (subst σ b)
  | sub a b => sub (subst σ a) (subst σ b)
  | mul a b => mul (subst σ a) (subst σ b)
  | div a b => div (subst σ a) (subst σ b)
  | neg a => neg (subst σ a)
  | pow a k => pow (subst σ a) k
  | sqrt a => sqrt (subst σ a)
  | exp a => exp (subst σ a)
  | log a => log (subst σ a)
  | pi => pi
  | sin a => sin (subst σ a)
  | cos a => cos (subst σ a)
  | table a pts => table (subst σ a) pts
  | table2 a b rows => table2 (subst σ a) (subst σ b) rows
  | atan a => atan (subst σ a)
  | asin a => asin (subst σ a)

/-- **Substituting then evaluating is evaluating at the substituted values.** -/
theorem eval_subst (x : ℕ → ℝ) (σ : ℕ → Formula) (f : Formula) :
    eval x (subst σ f) = eval (fun j => eval x (σ j)) f := by
  induction f <;> simp [subst, eval, *]

/-- The formula `c₀ g₀ + … + cₙ₋₁ gₙ₋₁`. -/
def combo {n : ℕ} (c : Fin n → ℚ) (gs : Fin n → Formula) : Formula :=
  (List.finRange n).foldr (fun k acc => add (mul (const (c k)) (gs k)) acc) (const 0)

lemma eval_foldr {n : ℕ} (x : ℕ → ℝ) (c : Fin n → ℚ) (gs : Fin n → Formula) (L : List (Fin n)) :
    eval x (L.foldr (fun k acc => add (mul (const (c k)) (gs k)) acc) (const 0)) =
      (L.map fun k => (c k : ℝ) * eval x (gs k)).sum := by
  induction L with
  | nil => simp [eval]
  | cons k L ih => simp [eval, ih]

/-- The value of `combo` is the sum `∑ₖ cₖ gₖ`. -/
theorem eval_combo {n : ℕ} (x : ℕ → ℝ) (c : Fin n → ℚ) (gs : Fin n → Formula) :
    eval x (combo c gs) = ∑ k, (c k : ℝ) * eval x (gs k) := by
  rw [combo, eval_foldr, Fin.sum_univ_def]

end Formula

namespace ODECoord

open ODECheck

variable {n : ℕ}

/-- A matrix times a vector, in `ℝ`. -/
noncomputable def mv (M : Fin n → Fin n → ℚ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ k, (M i k : ℝ) * v k

/-- A matrix times a vector, in `ℚ`. -/
def mvQ (M : Fin n → Fin n → ℚ) (v : Fin n → ℚ) : Fin n → ℚ := fun i => ∑ k, M i k * v k

lemma toRv_mvQ (M : Fin n → Fin n → ℚ) (v : Fin n → ℚ) : toRv (mvQ M v) = mv M (toRv v) := by
  funext i; simp [toRv, mvQ, mv]

/-- `P Q = I`. -/
def IsInv (P Q : Fin n → Fin n → ℚ) : Prop :=
  ∀ i j, ∑ k, P i k * Q k j = if i = j then 1 else 0

instance (P Q : Fin n → Fin n → ℚ) : Decidable (IsInv P Q) := by unfold IsInv; infer_instance

lemma mv_mv {P Q : Fin n → Fin n → ℚ} (h : IsInv P Q) (v : Fin n → ℝ) : mv P (mv Q v) = v := by
  funext i
  simp only [mv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ k, (P i k : ℝ) * ((Q k j : ℝ) * v j) = (if i = j then 1 else 0) * v j := by
    intro j
    have e : ∑ k, (P i k : ℝ) * (Q k j : ℝ) = if i = j then 1 else 0 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (h i j)
      simp only [Rat.cast_sum, Rat.cast_mul] at this
      rw [this]; split_ifs <;> simp
    calc ∑ k, (P i k : ℝ) * ((Q k j : ℝ) * v j) = (∑ k, (P i k : ℝ) * (Q k j : ℝ)) * v j := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [e]
  simp only [this]
  simp

lemma mv_sub (M : Fin n → Fin n → ℚ) (a b : Fin n → ℝ) : mv M (a - b) = mv M a - mv M b := by
  funext i; simp [mv, mul_sub, Finset.sum_sub_distrib]

/-- The inputs after the substitution: input `j < n` becomes row `j` of `P` times the new
coordinates; the time and the parameters stay. -/
def sub (P : Fin n → Fin n → ℚ) : ℕ → Formula := fun j =>
  if h : j < n then Formula.combo (P ⟨j, h⟩) (fun k => .var k) else .var j

/-- The right-hand sides in the new coordinates: `G = Q F(t, P w)`. -/
def Gs (P Q : Fin n → Fin n → ℚ) (fs : Fin n → Formula) : Fin n → Formula :=
  fun i => Formula.combo (Q i) (fun k => (fs k).subst (sub P))

lemma env_sub (P : Fin n → Fin n → ℚ) (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (fun j => (sub P j).eval (env n w t p)) = env n (mv P w) t p := by
  funext j
  by_cases h : j < n
  · simp only [sub, h, dite_true, Formula.eval_combo, Formula.eval, env, mv]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt]
  · simp [sub, h, Formula.eval, env]

/-- **The right-hand sides in the new coordinates are `Q F(t, P w)`.** -/
lemma field_Gs (P Q : Fin n → Fin n → ℚ) (fs : Fin n → Formula) (p : ℕ → ℝ) (t : ℝ)
    (w : Fin n → ℝ) : field (Gs P Q fs) p t w = mv Q (field fs p t (mv P w)) := by
  funext i
  simp only [field, Gs, Formula.eval_combo, Formula.eval_subst, env_sub, mv]

/-- **If `x` solves the system, `Q x` solves the system in the new coordinates** (when
`P Q = I`). -/
theorem solves {P Q : Fin n → Fin n → ℚ} (h : IsInv P Q) (fs : Fin n → Formula) (p : ℕ → ℝ)
    {x : ℝ → Fin n → ℝ} {t : ℝ} {s : Set ℝ} (hx : HasDerivWithinAt x (field fs p t (x t)) s t) :
    HasDerivWithinAt (fun u => mv Q (x u)) (field (Gs P Q fs) p t (mv Q (x t))) s t := by
  rw [field_Gs, mv_mv h]
  refine hasDerivWithinAt_pi.2 fun i => ?_
  simp only [mv]
  exact HasDerivWithinAt.fun_sum fun k _ => ((hasDerivWithinAt_pi.1 hx) k).const_mul _

/-! ### The rate check for lengths measured by Pythagoras -/

/-- The largest size of `σ + τ` for `σ` and `τ` in two ranges (`0` if a range is missing). -/
def pairAbs : Option (Interval ℚ) → Option (Interval ℚ) → ℚ
  | some a, some b => max |a.lo + b.lo| |a.hi + b.hi|
  | _, _ => 0

lemma pairAbs_comm (A B : Option (Interval ℚ)) : pairAbs A B = pairAbs B A := by
  cases A <;> cases B <;> simp [pairAbs, add_comm]

lemma abs_add_le_pairAbs {σ τ : ℝ} {a b : Interval ℚ} (ha : Interval.Mem σ (Formula.toR a))
    (hb : Interval.Mem τ (Formula.toR b)) : |σ + τ| ≤ (pairAbs (some a) (some b) : ℝ) := by
  have h1 : ((a.lo : ℚ) : ℝ) ≤ σ := ha.1
  have h2 : σ ≤ ((a.hi : ℚ) : ℝ) := ha.2
  have h3 : ((b.lo : ℚ) : ℝ) ≤ τ := hb.1
  have h4 : τ ≤ ((b.hi : ℚ) : ℝ) := hb.2
  simp only [pairAbs]
  push_cast
  rw [abs_le]
  constructor
  · have := le_max_left |(a.lo : ℝ) + b.lo| |(a.hi : ℝ) + b.hi|
    have := neg_abs_le ((a.lo : ℝ) + b.lo)
    linarith
  · have := le_max_right |(a.lo : ℝ) + b.lo| |(a.hi : ℝ) + b.hi|
    have := le_abs_self ((a.hi : ℝ) + b.hi)
    linarith

/-- How much values `i` and `j` push each other apart: the largest size of the sum of the slope
of formula `i` in value `j` and of formula `j` in value `i` (`0` for `j = i`). In a turning motion
the two slopes nearly cancel. -/
def cross (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (i j : Fin n) : ℚ :=
  if j = i then 0 else pairAbs (Formula.slope bx j (fs i)) (Formula.slope bx i (fs j))

lemma cross_comm (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (i j : Fin n) :
    cross fs bx i j = cross fs bx j i := by
  unfold cross
  by_cases h : j = i
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false, pairAbs_comm]

/-- How fast value `i` can move away: its highest slope in itself plus half the pushes. -/
def rateE (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (i : Fin n) : ℚ :=
  hiOf (Formula.slope bx i (fs i)) + (∑ j, cross fs bx i j) / 2

/-- The rate check: every slope range in a state value exists, and every `rateE` is at most `μ`
(`μ` may be below 0: then errors shrink). -/
def RateOkE (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (μ : ℚ) : Prop :=
  (∀ i j : Fin n, (Formula.slope bx j (fs i)).isSome) ∧ ∀ i, rateE fs bx i ≤ μ

instance (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (μ : ℚ) :
    Decidable (RateOkE fs bx μ) := by unfold RateOkE; infer_instance

/-- **What the rate check gives**: for two states in the box (same time and parameters), the
system pulls them together at rate `μ`: `∑ᵢ (zᵢ − yᵢ)(Fᵢ(z) − Fᵢ(y)) ≤ μ ‖z − y‖²`. -/
theorem rateE_le {fs : Fin n → Formula} {lo hi : Fin n → ℚ} {tI : Interval ℚ}
    {params : Array (Interval ℚ)} {μ : ℚ} (h : RateOkE fs (box n lo hi tI params) μ)
    {z y : Fin n → ℝ} {t : ℝ} {p : ℕ → ℝ}
    (hz : ∀ j, (lo j : ℝ) ≤ z j ∧ z j ≤ hi j) (hy : ∀ j, (lo j : ℝ) ≤ y j ∧ y j ≤ hi j)
    (ht : Interval.Mem t (Formula.toR tI)) (hp : ParamsIn params p) :
    ∑ i, (z i - y i) * (field fs p t z i - field fs p t y i) ≤ μ * ODE.en (z - y) ^ 2 := by
  obtain ⟨hsome, hrate⟩ := h
  set bx := box n lo hi tI params
  choose σ hσ e using fun i => decomp (fs := fs) i (hsome i) hz hy ht hp
  set g : Fin n → ℝ := fun j => z j - y j with hg
  have hmem : ∀ i j : Fin n, ∃ S, Formula.slope bx j (fs i) = some S ∧
      Interval.Mem (σ i j) (Formula.toR S) := by
    intro i j
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (hsome i j)
    exact ⟨S, hS, hσ i j S hS⟩
  set c : Fin n → Fin n → ℝ := fun i j => (cross fs bx i j : ℝ) with hc
  set T : Fin n → Fin n → ℝ := fun i j => if j = i then 0 else σ i j * g i * g j with hT
  -- The sum, split into the own slopes and the pushes.
  have hsplit : ∑ i, (z i - y i) * (field fs p t z i - field fs p t y i) =
      ∑ i, σ i i * g i ^ 2 + ∑ i, ∑ j, T i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e i, Finset.mul_sum]
    have : ∀ j, (z i - y i) * (σ i j * (z j - y j)) =
        (if j = i then σ i i * g i ^ 2 else 0) + T i j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hT, hg]; ring
      · simp [hT, hj, hg]; ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  -- Own slopes.
  have hdiag : ∀ i : Fin n, σ i i * g i ^ 2 ≤ (hiOf (Formula.slope bx i (fs i)) : ℝ) * g i ^ 2 := by
    intro i
    obtain ⟨S, hS, hm⟩ := hmem i i
    rw [hS]
    exact mul_le_mul_of_nonneg_right hm.2 (sq_nonneg _)
  -- Pushes, paired.
  have hpair : ∀ i j : Fin n, T i j + T j i ≤ c i j * (g i ^ 2 + g j ^ 2) / 2 := by
    intro i j
    by_cases hj : j = i
    · subst hj; simp [hT, hc, cross]
    · obtain ⟨S1, hS1, hm1⟩ := hmem i j
      obtain ⟨S2, hS2, hm2⟩ := hmem j i
      have hab := abs_add_le_pairAbs hm1 hm2
      have hcij : c i j = (pairAbs (some S1) (some S2) : ℝ) := by
        simp only [hc, cross, hj, ite_false, hS1, hS2]
      have e2 : T i j + T j i = (σ i j + σ j i) * (g i * g j) := by
        simp only [hT, hj, Ne.symm hj, ite_false]; ring
      rw [e2, hcij]
      have hgg : |g i * g j| ≤ (g i ^ 2 + g j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|g i| - |g j|), sq_abs (g i), sq_abs (g j)]
      calc (σ i j + σ j i) * (g i * g j) ≤ |(σ i j + σ j i) * (g i * g j)| := le_abs_self _
        _ = |σ i j + σ j i| * |g i * g j| := abs_mul _ _
        _ ≤ (pairAbs (some S1) (some S2) : ℝ) * ((g i ^ 2 + g j ^ 2) / 2) :=
            mul_le_mul hab hgg (abs_nonneg _) ((abs_nonneg _).trans hab)
        _ = _ := by ring
  have hoff : ∑ i, ∑ j, T i j ≤ ∑ i, g i ^ 2 * ((∑ j, c i j) / 2) := by
    have h2 : 2 * ∑ i, ∑ j, T i j = ∑ i, ∑ j, (T i j + T j i) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    have h3 : ∑ i, ∑ j, (T i j + T j i) ≤ ∑ i, ∑ j, c i j * (g i ^ 2 + g j ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    have h4 : ∑ i, ∑ j, c i j * (g i ^ 2 + g j ^ 2) / 2 = ∑ i, ∑ j, c i j * g i ^ 2 := by
      have h5 : ∑ i, ∑ j, c i j * g j ^ 2 = ∑ i, ∑ j, c i j * g i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hc, cross_comm fs bx j i]
      have : ∀ i j, c i j * (g i ^ 2 + g j ^ 2) / 2 = (c i j * g i ^ 2 + c i j * g j ^ 2) / 2 :=
        fun i j => by ring
      simp only [this, ← Finset.sum_div, Finset.sum_add_distrib, h5]
      ring
    have h6 : ∑ i, ∑ j, c i j * g i ^ 2 = ∑ i, g i ^ 2 * ∑ j, c i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have h7 : ∑ i, g i ^ 2 * ((∑ j, c i j) / 2) = (∑ i, g i ^ 2 * ∑ j, c i j) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h7, ← h6, ← h4]
    linarith
  rw [hsplit]
  have hsum : ∑ i, σ i i * g i ^ 2 + ∑ i, ∑ j, T i j ≤ ∑ i, g i ^ 2 * (rateE fs bx i : ℝ) := by
    have : ∑ i, g i ^ 2 * (rateE fs bx i : ℝ) =
        ∑ i : Fin n, (hiOf (Formula.slope bx i (fs i)) : ℝ) * g i ^ 2 +
          ∑ i, g i ^ 2 * ((∑ j, c i j) / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rateE, hc]; push_cast; ring
    rw [this]
    exact add_le_add (Finset.sum_le_sum fun i _ => hdiag i) hoff
  refine hsum.trans ?_
  rw [ODE.en_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hrate i
  have hμ : (rateE fs bx i : ℝ) ≤ μ := by exact_mod_cast this
  have : g i ^ 2 = (z - y) i ^ 2 := rfl
  rw [← this]
  nlinarith [sq_nonneg (g i)]

/-! ### Steps and trajectories in the new coordinates -/

/-- The checks of one step in the new coordinates, from `(a, y0)` to `(b, y1)`: start error
`δ > 0`, defect `ε` per value (so at most `n ε` as a length), rate `K` (any sign), tube radius `R`,
end error `e`. -/
def StepOkE (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 y1 : Fin n → ℚ) (δ ε K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧
    DefectOk gs (box n (lowOf y0 y1 0) (highOf y0 y1 0) ⟨a, b⟩ params) (dir a b y0 y1) ε ∧
    RateOkE gs (box n (lowOf y0 y1 R) (highOf y0 y1 R) ⟨a, b⟩ params) K ∧
    gbUp δ K (n * ε) (b - a) ≤ e ∧ δ < R ∧ e < R

instance (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ) (y0 y1 : Fin n → ℚ)
    (δ ε K R e : ℚ) : Decidable (StepOkE gs params a b y0 y1 δ ε K R e) := by
  unfold StepOkE; infer_instance

/-- **On a checked step, every true solution that starts within `δ` (as a length) stays within
`max δ e` of the solver's line, and ends within `e` of it.** -/
theorem step_boundE {gs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 y1 : Fin n → ℚ} {δ ε K R e : ℚ} (h : StepOkE gs params a b y0 y1 δ ε K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p) {w : ℝ → Fin n → ℝ}
    (hc : ContinuousOn w (Icc (a : ℝ) b))
    (hw : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt w (field gs p t (w t)) (Ici t) t)
    (h0 : ODE.en (w a - toRv y0) ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b,
      ODE.en (w t - ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t) ≤ max δ e) ∧
      ODE.en (w b - toRv y1) ≤ e := by
  obtain ⟨hab, hδ, hε, hdef, hrate, hgb, hδR, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by linarith
  have hnε : (0 : ℚ) ≤ n * ε := by positivity
  have tI : ∀ t ∈ Icc (a : ℝ) b, Interval.Mem t (Formula.toR ⟨a, b⟩) := fun t ht => ht
  have hgb' : gronwallBound δ K ((n * ε : ℚ) : ℝ) ((b : ℝ) - a) ≤ e := by
    have := gronwallBound_le_gbUp (K := K) (h := b - a) hδ.le hnε
    push_cast at this ⊢
    exact this.trans (by exact_mod_cast hgb)
  have hmax : ∀ t ∈ Icc (a : ℝ) b,
      gronwallBound δ K ((n * ε : ℚ) : ℝ) (t - a) ≤ max (δ : ℝ) e := by
    intro t ht
    refine (ODE.gronwallBound_le_max (by linarith [ht.1]) (by linarith [ht.2] :
      t - a ≤ (b : ℝ) - a)).trans ?_
    exact max_le_max le_rfl hgb'
  have hmR : max (δ : ℝ) e < R := by
    rw [max_lt_iff]; constructor <;> exact_mod_cast (by assumption : _ < R)
  have key := ODE.tube_bound_en (F := field gs p) (x := w) (y0 := toRv y0)
    (d := toRv (dir a b y0 y1)) (δ := δ) (μ := K) (ε := ((n * ε : ℚ) : ℝ)) (R := R)
    (R' := max (δ : ℝ) e) hab' (by exact_mod_cast hδ) (by exact_mod_cast hnε) ?_ ?_ hmax hmR hc hw
    (by simpa [toRv] using h0)
  · refine ⟨fun t ht => ?_, ?_⟩
    · have := (key t ht).trans (hmax t ht)
      simpa only [Rat.cast_max] using this
    · have := (key b ⟨hab', le_rfl⟩).trans hgb'
      rwa [line_end hab] at this
  · -- defect: each value within `ε`, so the length within `n ε`
    intro t ht
    have hin := inBox (fun j => line_mem hab y0 y1 0 le_rfl ht j) (tI t ht) hp
    refine (ODE.en_le_sum _).trans ?_
    have : ∀ i, |(field gs p t (ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t) -
        toRv (dir a b y0 y1)) i| ≤ ε := by
      intro i
      have := defect_le hdef hin i
      simpa [field, toRv] using this
    calc ∑ i, |(field gs p t (ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t) -
          toRv (dir a b y0 y1)) i| ≤ ∑ _i : Fin n, (ε : ℝ) := Finset.sum_le_sum fun i _ => this i
      _ = ((n * ε : ℚ) : ℝ) := by simp
  · -- rate
    intro t ht z hz
    have hzj : ∀ j, ((lowOf y0 y1 R j : ℚ) : ℝ) ≤ z j ∧ z j ≤ ((highOf y0 y1 R j : ℚ) : ℝ) := by
      intro j
      have hl := line_mem hab y0 y1 0 le_rfl ht j
      have hd : |z j - ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j| ≤ R := by
        have := ODE.abs_le_en (z - ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t) j
        simp only [Pi.sub_apply] at this
        exact this.trans hz
      have := abs_le.1 hd
      simp only [lowOf, highOf] at hl ⊢
      push_cast at hl ⊢
      constructor <;> linarith [hl.1, hl.2, this.1, this.2]
    have hyj : ∀ j, ((lowOf y0 y1 R j : ℚ) : ℝ) ≤
        ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j ∧
        ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j ≤ ((highOf y0 y1 R j : ℚ) : ℝ) :=
      fun j => line_mem hab y0 y1 R hR ht j
    exact rateE_le hrate hzj hyj (tI t ht) hp

/-- Sum of the sizes of row `j` of `P`: a change of length `r` in the new coordinates changes
state value `j` by at most this times `r`. -/
def rowAbs (P : Fin n → Fin n → ℚ) (j : Fin n) : ℚ := ∑ k, |P j k|

/-- Sum of the sizes of all entries of `Q`: a change of at most `r` in every state value changes
the new coordinates by a length of at most this times `r`. -/
def allAbs (Q : Fin n → Fin n → ℚ) : ℚ := ∑ i, ∑ k, |Q i k|

/-- A trajectory in new coordinates: `P Q = I`, the start error `δ` of the state becomes
`allAbs Q · δ ≤ E 0`, and every step passes its checks in the new coordinates. -/
def TrajOkE (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  IsInv P Q ∧ allAbs Q * δ ≤ E 0 ∧
    ∀ i < N, StepOkE (Gs P Q fs) params (T i) (T (i + 1)) (mvQ Q (Y i)) (mvQ Q (Y (i + 1)))
      (E i) (Eps i) (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkE fs P Q params N T Y δ E Eps Ks R) := by
  unfold TrajOkE; infer_instance

/-- The limit check in the state: on step `i`, value `j` of the line, widened by `rowAbs P j`
times the step's error, stays within the limits. -/
def LimitsOkE (P : Fin n → Fin n → ℚ) (N : ℕ) (Y : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowOf (Y i) (Y (i + 1)) (rowAbs P j * stepErr E i) j) ∧
    (∀ u ∈ high j, highOf (Y i) (Y (i + 1)) (rowAbs P j * stepErr E i) j ≤ u)

instance (P : Fin n → Fin n → ℚ) (N : ℕ) (Y : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Decidable (LimitsOkE P N Y E low high) := by
  unfold LimitsOkE; infer_instance

/-- The line in a step is a mix of its two ends. -/
lemma line_eq {a b : ℚ} (hab : a < b) (y0 y1 : Fin n → ℚ) (t : ℝ) (j : Fin n) :
    ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j =
      (1 - (t - a) / ((b : ℝ) - a)) * y0 j + (t - a) / ((b : ℝ) - a) * y1 j := by
  have hh : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  simp only [ODE.line, toRv, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **In the new coordinates, every true solution that starts within `δ` of the first state (in
every value) stays within the limits at every time from `T 0` to `T N`.** -/
theorem within_limitsE {fs : Fin n → Formula} {P Q : Fin n → Fin n → ℚ}
    {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N) {T : ℕ → ℚ} {Y : ℕ → Fin n → ℚ} {δ : ℚ}
    {E Eps Ks : ℕ → ℚ} {R : ℚ} {low high : Fin n → Option ℚ}
    (h : TrajOkE fs P Q params N T Y δ E Eps Ks R) (hl : LimitsOkE P N Y E low high)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hinv, hE0, hs⟩ := h
  set w : ℝ → Fin n → ℝ := fun u => mv Q (x u) with hw
  set Yw : ℕ → Fin n → ℚ := fun i => mvQ Q (Y i) with hYw
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (hs i hi).1
  have hmono := times_mono hT
  have hwc : ContinuousOn w (Icc (T 0 : ℝ) (T N)) := by
    refine continuousOn_pi.2 fun i => ?_
    simp only [hw, mv]
    exact continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul ((continuous_apply k).comp_continuousOn hc)
  have hwd : ∀ t ∈ Ico (T 0 : ℝ) (T N),
      HasDerivWithinAt w (field (Gs P Q fs) p t (w t)) (Ici t) t :=
    fun t ht => solves hinv fs p (hx t ht)
  -- The start, as a length in the new coordinates.
  have hw0 : ODE.en (w (T 0) - toRv (Yw 0)) ≤ E 0 := by
    have e : w (T 0) - toRv (Yw 0) = mv Q (x (T 0) - toRv (Y 0)) := by
      rw [hYw, toRv_mvQ, mv_sub]
    rw [e]
    refine (ODE.en_le_sum _).trans ?_
    have hv : ∀ k, |(x (T 0) - toRv (Y 0)) k| ≤ δ := fun k => by
      have := norm_le_pi_norm (x (T 0) - toRv (Y 0)) k
      rw [Real.norm_eq_abs] at this
      exact this.trans h0
    calc ∑ i, |mv Q (x (T 0) - toRv (Y 0)) i|
        ≤ ∑ i, ∑ k, |(Q i k : ℝ)| * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [mv]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)
      _ = ((allAbs Q * δ : ℚ) : ℝ) := by
          simp only [allAbs]; push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      _ ≤ E 0 := by exact_mod_cast hE0
  -- The error at each time, by induction.
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ODE.en (w (T i) - toRv (Yw i)) ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)), ODE.en (w t - ODE.line (toRv (Yw i))
        (toRv (dir (T i) (T (i + 1)) (Yw i) (Yw (i + 1)))) (T i) t) ≤ max (E i) (E (i + 1))) ∧
      ODE.en (w (T (i + 1)) - toRv (Yw (i + 1))) ≤ E (i + 1) := fun i hi hstart =>
    step_boundE (hs i hi) hp (hwc.mono (hsub i hi))
      (fun t ht => hwd t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i ≤ N, ODE.en (w (T i) - toRv (Yw i)) ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact hw0
    | succ i ih => intro hi; exact (stepAt i (by omega) (ih (by omega))).2
  -- The step that holds `t`, and the error there, back in the state.
  obtain ⟨i, hi, hti⟩ := ODECheck.cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi.le)).1 t hti
  have hab := hT i hi
  set l := (t - T i) / ((T (i + 1) : ℝ) - T i) with hlD
  have hh : (0 : ℝ) < T (i + 1) - T i := by
    have : (T i : ℝ) < T (i + 1) := by exact_mod_cast hab
    linarith
  have l0 : 0 ≤ l := div_nonneg (by linarith [hti.1]) hh.le
  have l1 : l ≤ 1 := by rw [hlD, div_le_one hh]; linarith [hti.2]
  have hx' : x t = mv P (w t) := (mv_mv hinv (x t)).symm
  have hline : mv P (ODE.line (toRv (Yw i)) (toRv (dir (T i) (T (i + 1)) (Yw i) (Yw (i + 1))))
      (T i) t) j = (1 - l) * Y i j + l * Y (i + 1) j := by
    have e : ODE.line (toRv (Yw i)) (toRv (dir (T i) (T (i + 1)) (Yw i) (Yw (i + 1)))) (T i) t =
        (1 - l) • mv Q (toRv (Y i)) + l • mv Q (toRv (Y (i + 1))) := by
      funext k
      rw [line_eq hab, hYw]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← toRv_mvQ]
      rfl
    have lin : ∀ (c d : ℝ) (u v : Fin n → ℝ), mv P (c • u + d • v) = c • mv P u + d • mv P v := by
      intro c d u v; funext k
      simp only [mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [e, lin, mv_mv hinv, mv_mv hinv]
    simp [toRv]
  have hd : |x t j - ((1 - l) * Y i j + l * Y (i + 1) j)| ≤
      ((rowAbs P j * stepErr E i : ℚ) : ℝ) := by
    rw [← hline, hx']
    set g := w t - ODE.line (toRv (Yw i)) (toRv (dir (T i) (T (i + 1)) (Yw i) (Yw (i + 1))))
      (T i) t with hg
    have e2 : mv P (w t) j - mv P (ODE.line (toRv (Yw i))
        (toRv (dir (T i) (T (i + 1)) (Yw i) (Yw (i + 1)))) (T i) t) j = mv P g j := by
      rw [hg, mv_sub]; rfl
    rw [e2]
    have hb' : ODE.en g ≤ ((stepErr E i : ℚ) : ℝ) := by
      simpa only [stepErr, Rat.cast_max] using hb
    simp only [mv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |(P j k : ℝ) * g k| ≤ ∑ k, |(P j k : ℝ)| * ((stepErr E i : ℚ) : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((ODE.abs_le_en g k).trans hb') (abs_nonneg _)
      _ = ((rowAbs P j * stepErr E i : ℚ) : ℝ) := by
          simp only [rowAbs]; push_cast; rw [Finset.sum_mul]
  have hd' := abs_le.1 hd
  obtain ⟨hl1, hl2⟩ := hl i hi j
  have hmin : (min (Y i j : ℝ) (Y (i + 1) j)) ≤ (1 - l) * Y i j + l * Y (i + 1) j := by
    have h1 := min_le_left ((Y i j : ℚ) : ℝ) (Y (i + 1) j)
    have h2 := min_le_right ((Y i j : ℚ) : ℝ) (Y (i + 1) j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left h2 l0]
  have hmaxl : (1 - l) * Y i j + l * Y (i + 1) j ≤ (max (Y i j : ℝ) (Y (i + 1) j)) := by
    have h1 := le_max_left ((Y i j : ℚ) : ℝ) (Y (i + 1) j)
    have h2 := le_max_right ((Y i j : ℚ) : ℝ) (Y (i + 1) j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left h2 l0]
  constructor
  · intro u hu
    have c : (u : ℝ) ≤ ((lowOf (Y i) (Y (i + 1)) (rowAbs P j * stepErr E i) j : ℚ) : ℝ) := by
      exact_mod_cast hl1 u hu
    simp only [lowOf] at c
    push_cast at c hd'
    linarith
  · intro u hu
    have c : ((highOf (Y i) (Y (i + 1)) (rowAbs P j * stepErr E i) j : ℚ) : ℝ) ≤ u := by
      exact_mod_cast hl2 u hu
    simp only [highOf] at c
    push_cast at c hd'
    linarith

end ODECoord

end Englib
