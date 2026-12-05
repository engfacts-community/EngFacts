/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ODE
import Englib.Core.Slope

/-!
# Checking a trajectory with formulas

A system `x' = F(t, x, p)` with `n` state values is written as `n` formulas. In each formula the
inputs `0, …, n − 1` are the state, input `n` is the time `t`, and the inputs after that are
parameters `p` (each with a range). A solver gives times `T₀ < T₁ < … < T_N` and states `Y₀, …, Y_N`
joined by straight lines.

On each step the checker proves, with exact fractions:

* the *defect*: the range of each formula on the step (state between `Yᵢ` and `Yᵢ₊₁`) lies within
  `ε` of the line's slope;
* a *Lipschitz bound* `K`: within `R` of the line, each formula changes by at most `K` times the
  largest change of a state value (from the slope ranges of `Englib.Core.Slope`);
* the Grönwall bound with an exact upper bound of `exp`.

## Main definitions

* `ODECheck.env n z t p`: the formula inputs for state `z`, time `t` and parameters `p`.
* `ODECheck.field fs p t z`: the right-hand side `F(t, z, p)`.
* `ODECheck.box n lo hi tI params`: the input ranges of a step.
* `ODECheck.DefectOk`, `ODECheck.LipOk`: the two checks.
* `ODECheck.gbHi`: an exact upper bound of the Grönwall bound.

## Main statements

* `ODECheck.defect_le`, `ODECheck.lip_le`: **what the checks give**.
* `ODECheck.gronwallBound_le_gbHi`: **the Grönwall bound is at most `gbHi`**.

## Tags

ordinary differential equation, Lipschitz, defect, validated integration
-/

open Set

namespace Englib

namespace ODECheck

/-- The formula inputs: the state, then the time, then the parameters. -/
noncomputable def env (n : ℕ) (z : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) : ℕ → ℝ := fun j =>
  if h : j < n then z ⟨j, h⟩ else if j = n then t else p (j - n - 1)

/-- The right-hand side `F(t, z, p)`. -/
noncomputable def field {n : ℕ} (fs : Fin n → Formula) (p : ℕ → ℝ) (t : ℝ) (z : Fin n → ℝ) :
    Fin n → ℝ := fun i => (fs i).eval (env n z t p)

/-- Range of input `j` of a step: the state ranges, the time range, then the parameter ranges. -/
def boxAt (n : ℕ) (lo hi : Fin n → ℚ) (tI : Interval ℚ) (params : Array (Interval ℚ)) (j : ℕ) :
    Interval ℚ :=
  if h : j < n then ⟨lo ⟨j, h⟩, hi ⟨j, h⟩⟩ else if j = n then tI else params.getD (j - n - 1) ⟨0, 0⟩

/-- The input ranges of a step. -/
def box (n : ℕ) (lo hi : Fin n → ℚ) (tI : Interval ℚ) (params : Array (Interval ℚ)) :
    Array (Interval ℚ) :=
  Array.ofFn fun j : Fin (n + 1 + params.size) => boxAt n lo hi tI params j

/-- The parameters lie in their ranges. -/
def ParamsIn (params : Array (Interval ℚ)) (p : ℕ → ℝ) : Prop :=
  ∀ m (h : m < params.size), Interval.Mem (p m) (Formula.toR params[m])

/-- **State, time and parameters in their ranges give inputs in the box.** -/
lemma inBox {n : ℕ} {lo hi : Fin n → ℚ} {tI : Interval ℚ} {params : Array (Interval ℚ)}
    {z : Fin n → ℝ} {t : ℝ} {p : ℕ → ℝ} (hz : ∀ j, (lo j : ℝ) ≤ z j ∧ z j ≤ hi j)
    (ht : Interval.Mem t (Formula.toR tI)) (hp : ParamsIn params p) :
    Formula.InBox (box n lo hi tI params) (env n z t p) := by
  intro j hj
  simp only [box, Array.size_ofFn] at hj
  simp only [box, Array.getElem_ofFn, boxAt, env]
  by_cases h1 : j < n
  · simp only [h1, dite_true]
    exact hz ⟨j, h1⟩
  · simp only [h1, dite_false]
    by_cases h2 : j = n
    · simp only [h2, ite_true]; exact ht
    · simp only [h2, ite_false]
      have hm : j - n - 1 < params.size := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm, Option.getD_some]
      exact hp _ hm

/-- Largest size of a slope range (`0` when there is none). -/
def absHi : Option (Interval ℚ) → ℚ
  | some S => max |S.lo| |S.hi|
  | none => 0

/-- The defect check for one formula: on the box, it lies within `ε` of `c`. -/
def DefectAt (f : Formula) (bx : Array (Interval ℚ)) (c ε : ℚ) : Prop :=
  match Formula.enclose bx f with
  | some J => c - ε ≤ J.lo ∧ J.hi ≤ c + ε
  | none => False

instance (f : Formula) (bx : Array (Interval ℚ)) (c ε : ℚ) : Decidable (DefectAt f bx c ε) := by
  unfold DefectAt; split <;> infer_instance

/-- The defect check: on the box, each formula lies within `ε` of `d`. -/
def DefectOk {n : ℕ} (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (d : Fin n → ℚ) (ε : ℚ) :
    Prop :=
  ∀ i, DefectAt (fs i) bx (d i) ε

/-- The Lipschitz check: every slope range in a state value exists, and their sizes add up to at
most `K` for each formula. -/
def LipOk {n : ℕ} (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (K : ℚ) : Prop :=
  ∀ i, (∀ j : Fin n, (Formula.slope bx j (fs i)).isSome) ∧
    ∑ j : Fin n, absHi (Formula.slope bx j (fs i)) ≤ K

instance {n : ℕ} (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (d : Fin n → ℚ) (ε : ℚ) :
    Decidable (DefectOk fs bx d ε) := by
  unfold DefectOk; infer_instance

instance {n : ℕ} (fs : Fin n → Formula) (bx : Array (Interval ℚ)) (K : ℚ) :
    Decidable (LipOk fs bx K) := by
  unfold LipOk; infer_instance

/-- **What the defect check gives**: for inputs in the box, each formula is within `ε` of `d`. -/
lemma defect_le {n : ℕ} {fs : Fin n → Formula} {bx : Array (Interval ℚ)} {d : Fin n → ℚ} {ε : ℚ}
    (h : DefectOk fs bx d ε) {x : ℕ → ℝ} (hx : Formula.InBox bx x) (i : Fin n) :
    |(fs i).eval x - d i| ≤ ε := by
  have hi := h i
  unfold DefectAt at hi
  split at hi
  · rename_i J hJ
    have hm := Formula.mem_enclose hx (fs i) hJ
    have h1 : ((J.lo : ℚ) : ℝ) ≤ (fs i).eval x := hm.1
    have h2 : (fs i).eval x ≤ ((J.hi : ℚ) : ℝ) := hm.2
    have a1 : ((d i - ε : ℚ) : ℝ) ≤ J.lo := by exact_mod_cast hi.1
    have a2 : ((J.hi : ℚ) : ℝ) ≤ ((d i + ε : ℚ) : ℝ) := by exact_mod_cast hi.2
    push_cast at a1 a2
    rw [abs_le]
    constructor <;> linarith
  · exact hi.elim

/-- A number in a range is at most `absHi` in size. -/
lemma abs_le_absHi {σ : ℝ} {S : Interval ℚ} (h : Interval.Mem σ (Formula.toR S)) :
    |σ| ≤ (absHi (some S) : ℝ) := by
  have h1 : ((S.lo : ℚ) : ℝ) ≤ σ := h.1
  have h2 : σ ≤ ((S.hi : ℚ) : ℝ) := h.2
  simp only [absHi]
  push_cast
  rw [abs_le]
  constructor
  · have := le_max_left |(S.lo : ℝ)| |(S.hi : ℝ)|
    have := neg_abs_le (S.lo : ℝ)
    linarith
  · have := le_max_right |(S.lo : ℝ)| |(S.hi : ℝ)|
    have := le_abs_self (S.hi : ℝ)
    linarith

/-- The state with its first `m` values from `z` and the rest from `y`. -/
def mix {n : ℕ} (z y : Fin n → ℝ) (m : ℕ) : Fin n → ℝ := fun j => if (j : ℕ) < m then z j else y j

lemma env_mix_succ {n : ℕ} (z y : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) (m : ℕ) (hm : m < n) :
    env n (mix z y (m + 1)) t p =
      Function.update (env n (mix z y m) t p) m (z ⟨m, hm⟩) := by
  funext j
  by_cases hj : j = m
  · subst hj; simp [env, mix, hm]
  · rw [Function.update_of_ne hj]
    simp only [env, mix]
    split_ifs <;> first | rfl | omega

lemma env_mix_self {n : ℕ} (z y : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) (m : ℕ) (hm : m < n) :
    env n (mix z y m) t p = Function.update (env n (mix z y m) t p) m (y ⟨m, hm⟩) := by
  funext j
  by_cases hj : j = m
  · subst hj; simp [env, mix, hm]
  · rw [Function.update_of_ne hj]

/-- **What the Lipschitz check gives**: for two states in the box (same time and parameters), each
formula changes by at most `K` times the largest change of a state value. -/
lemma lip_le {n : ℕ} {fs : Fin n → Formula} {lo hi : Fin n → ℚ} {tI : Interval ℚ}
    {params : Array (Interval ℚ)} {K : ℚ} (h : LipOk fs (box n lo hi tI params) K)
    {z y : Fin n → ℝ} {t : ℝ} {p : ℕ → ℝ}
    (hz : ∀ j, (lo j : ℝ) ≤ z j ∧ z j ≤ hi j) (hy : ∀ j, (lo j : ℝ) ≤ y j ∧ y j ≤ hi j)
    (ht : Interval.Mem t (Formula.toR tI)) (hp : ParamsIn params p) (i : Fin n) :
    |field fs p t z i - field fs p t y i| ≤ K * ‖z - y‖ := by
  obtain ⟨hsome, hsum⟩ := h i
  set bx := box n lo hi tI params
  have hmix : ∀ m, ∀ j, (lo j : ℝ) ≤ mix z y m j ∧ mix z y m j ≤ hi j := by
    intro m j; simp only [mix]; split_ifs; exacts [hz j, hy j]
  -- Telescoping, one state value at a time.
  have step : ∀ m ≤ n, |(fs i).eval (env n (mix z y m) t p) - (fs i).eval (env n y t p)| ≤
      ∑ j : Fin n, if (j : ℕ) < m then
        (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have : mix z y 0 = y := by funext j; simp [mix]
      simp [this]
    | succ m ih =>
      intro hm
      have hm' : m < n := hm
      have ih' := ih hm'.le
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 (hsome ⟨m, hm'⟩)
      have hs1 := inBox (hmix m) ht hp
      have hs2 := inBox (hmix (m + 1)) ht hp
      rw [env_mix_self z y t p m hm'] at hs1
      rw [env_mix_succ z y t p m hm'] at hs2
      obtain ⟨σ, hσ, e⟩ := Formula.slope_mem hs1 hs2 (fs i) hS
      rw [← env_mix_succ z y t p m hm', ← env_mix_self z y t p m hm'] at e
      have hσ' := abs_le_absHi hσ
      rw [← hS] at hσ'
      have hsplit : (∑ j : Fin n, if (j : ℕ) < m + 1 then
          (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| else 0) =
          (∑ j : Fin n, if (j : ℕ) < m then
            (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| else 0) +
          (absHi (Formula.slope bx m (fs i)) : ℝ) * |z ⟨m, hm'⟩ - y ⟨m, hm'⟩| := by
        have hj : ∀ j : Fin n, (if (j : ℕ) < m + 1 then
            (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| else 0) =
            (if (j : ℕ) < m then (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| else 0) +
            (if j = ⟨m, hm'⟩ then (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j|
              else 0) := by
          intro j
          by_cases h1 : (j : ℕ) < m
          · have h2 : j ≠ ⟨m, hm'⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
            simp [h1, h2, Nat.lt_succ_of_lt h1]
          · by_cases h3 : (j : ℕ) = m
            · have h4 : j = ⟨m, hm'⟩ := Fin.ext h3
              subst h4; simp
            · have h5 : ¬ (j : ℕ) < m + 1 := by omega
              have h6 : j ≠ ⟨m, hm'⟩ := fun e => h3 (by rw [e])
              simp [h1, h5, h6]
        rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsplit]
      calc |(fs i).eval (env n (mix z y (m + 1)) t p) - (fs i).eval (env n y t p)|
          ≤ |(fs i).eval (env n (mix z y (m + 1)) t p) - (fs i).eval (env n (mix z y m) t p)| +
            |(fs i).eval (env n (mix z y m) t p) - (fs i).eval (env n y t p)| :=
            abs_sub_le _ _ _
        _ ≤ _ := by
          rw [add_comm]
          refine add_le_add ih' ?_
          rw [e, abs_mul]
          exact mul_le_mul hσ' le_rfl (abs_nonneg _) (by
            have := abs_nonneg σ; linarith)
  have hn := step n le_rfl
  have hz' : mix z y n = z := by funext j; simp [mix, j.isLt]
  rw [hz'] at hn
  refine hn.trans ?_
  calc (∑ j : Fin n, if (j : ℕ) < n then
        (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| else 0)
      = ∑ j : Fin n, (absHi (Formula.slope bx j (fs i)) : ℝ) * |z j - y j| := by
        refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    _ ≤ ∑ j : Fin n, (absHi (Formula.slope bx j (fs i)) : ℝ) * ‖z - y‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h0 : (0 : ℝ) ≤ absHi (Formula.slope bx j (fs i)) := by
          unfold absHi; split
          · exact_mod_cast (abs_nonneg _).trans (le_max_left _ _)
          · simp
        refine mul_le_mul_of_nonneg_left ?_ h0
        have := norm_le_pi_norm (z - y) j
        simpa [Real.norm_eq_abs] using this
    _ = (∑ j : Fin n, (absHi (Formula.slope bx j (fs i)) : ℝ)) * ‖z - y‖ := by
        rw [Finset.sum_mul]
    _ ≤ K * ‖z - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast hsum

/-- An exact upper bound of the Grönwall bound `δ e^{K h} + ε (e^{K h} − 1) / K`, with `expHi`. -/
def gbHi (δ K ε h : ℚ) : ℚ :=
  δ * ExpBounds.expHi (K * h) + ε / K * (ExpBounds.expHi (K * h) - 1)

/-- **The Grönwall bound is at most `gbHi`** (for `K > 0`). -/
lemma gronwallBound_le_gbHi {δ K ε h : ℚ} (hδ : 0 ≤ δ) (hK : 0 < K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε h ≤ gbHi δ K ε h := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [gronwallBound_of_K_ne_0 hK']
  have he := ExpBounds.le_expHi (K * h)
  push_cast at he
  simp only [gbHi]
  push_cast
  have h1 : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h2 : (0 : ℝ) ≤ ε / K := div_nonneg (by exact_mod_cast hε) (by exact_mod_cast hK.le)
  nlinarith [mul_le_mul_of_nonneg_left he h1, mul_le_mul_of_nonneg_left he h2]

/-- An exact upper bound of the Grönwall bound for any `K ≥ 0`: `δ + ε h` when `K = 0`, else
`gbHi`. -/
def gbUp (δ K ε h : ℚ) : ℚ := if K = 0 then δ + ε * h else gbHi δ K ε h

/-- **The Grönwall bound is at most `gbUp`** (for `K ≥ 0`). -/
lemma gronwallBound_le_gbUp {δ K ε h : ℚ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε h ≤ gbUp δ K ε h := by
  unfold gbUp
  split_ifs with h0
  · subst h0
    simp [gronwallBound_K0]
  · exact gronwallBound_le_gbHi hδ (lt_of_le_of_ne hK (Ne.symm h0)) hε

/-- A rational vector seen in `ℝ`. -/
def toRv {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun j => v j

/-- Slope of the solver's line on a step from `a` to `b`. -/
def dir {n : ℕ} (a b : ℚ) (y0 y1 : Fin n → ℚ) : Fin n → ℚ := fun j => (y1 j - y0 j) / (b - a)

/-- Lowest state values on a step, minus `r`. -/
def lowOf {n : ℕ} (y0 y1 : Fin n → ℚ) (r : ℚ) : Fin n → ℚ := fun j => min (y0 j) (y1 j) - r

/-- Highest state values on a step, plus `r`. -/
def highOf {n : ℕ} (y0 y1 : Fin n → ℚ) (r : ℚ) : Fin n → ℚ := fun j => max (y0 j) (y1 j) + r

/-- The checks of one step from `(a, y0)` to `(b, y1)`: start error `δ`, defect `ε`, Lipschitz
bound `K`, tube radius `R`, end error `e`. -/
def StepOk {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 y1 : Fin n → ℚ) (δ ε K R e : ℚ) : Prop :=
  a < b ∧ 0 ≤ δ ∧ 0 ≤ ε ∧ 0 ≤ K ∧
    DefectOk fs (box n (lowOf y0 y1 0) (highOf y0 y1 0) ⟨a, b⟩ params) (dir a b y0 y1) ε ∧
    LipOk fs (box n (lowOf y0 y1 R) (highOf y0 y1 R) ⟨a, b⟩ params) K ∧
    gbUp δ K ε (b - a) ≤ e ∧ e < R

instance {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 y1 : Fin n → ℚ) (δ ε K R e : ℚ) : Decidable (StepOk fs params a b y0 y1 δ ε K R e) := by
  unfold StepOk; infer_instance

/-- On a step, the line stays between the lowest and highest values. -/
lemma line_mem {n : ℕ} {a b : ℚ} (hab : a < b) (y0 y1 : Fin n → ℚ) (r : ℚ) (hr : 0 ≤ r) {t : ℝ}
    (ht : t ∈ Icc (a : ℝ) b) (j : Fin n) :
    ((lowOf y0 y1 r j : ℚ) : ℝ) ≤ ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j ∧
      ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j ≤ ((highOf y0 y1 r j : ℚ) : ℝ) := by
  have hh : (0 : ℝ) < b - a := by have : (a : ℝ) < b := by exact_mod_cast hab
                                  linarith
  set l := (t - a) / ((b : ℝ) - a) with hl
  have l0 : 0 ≤ l := div_nonneg (by linarith [ht.1]) hh.le
  have l1 : l ≤ 1 := by rw [hl, div_le_one hh]; linarith [ht.2]
  have e : ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j = (1 - l) * y0 j + l * y1 j := by
    simp only [ODE.line, toRv, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl]
    push_cast
    field_simp
    ring
  rw [e]
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [lowOf, highOf]
  push_cast
  constructor
  · have h1 := min_le_left ((y0 j : ℚ) : ℝ) (y1 j)
    have h2 := min_le_right ((y0 j : ℚ) : ℝ) (y1 j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left h2 l0]
  · have h1 := le_max_left ((y0 j : ℚ) : ℝ) (y1 j)
    have h2 := le_max_right ((y0 j : ℚ) : ℝ) (y1 j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - l),
      mul_le_mul_of_nonneg_left h2 l0]

/-- At the end of a step the line reaches `y1`. -/
lemma line_end {n : ℕ} {a b : ℚ} (hab : a < b) (y0 y1 : Fin n → ℚ) :
    ODE.line (toRv y0) (toRv (dir a b y0 y1)) a b = toRv y1 := by
  have hh : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  funext j
  simp only [ODE.line, toRv, dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **On a checked step, every true solution that starts within `δ` stays within `e` of the
solver's line.** -/
theorem step_bound {n : ℕ} {fs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 y1 : Fin n → ℚ} {δ ε K R e : ℚ} (h : StepOk fs params a b y0 y1 δ ε K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p) {x : ℝ → Fin n → ℝ}
    (hc : ContinuousOn x (Icc (a : ℝ) b))
    (hx : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x a - toRv y0‖ ≤ δ) :
    ∀ t ∈ Icc (a : ℝ) b, ‖x t - ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t‖ ≤ e := by
  obtain ⟨hab, hδ, hε, hK, hdef, hlip, hgb, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by
    have : 0 ≤ gbUp δ K ε (b - a) := by
      have := gronwallBound_le_gbUp (h := b - a) hδ hK hε
      have h2 : (0 : ℝ) ≤ gronwallBound δ K ε ((b - a : ℚ) : ℝ) := by
        have hm := gronwallBound_mono (δ := (δ : ℝ)) (K := (K : ℝ)) (ε := (ε : ℝ))
          (by exact_mod_cast hδ) (by exact_mod_cast hε) (by exact_mod_cast hK)
          (show (0 : ℝ) ≤ ((b - a : ℚ) : ℝ) by push_cast; linarith)
        rw [gronwallBound_x0] at hm
        exact (by exact_mod_cast hδ : (0 : ℝ) ≤ δ).trans hm
      exact_mod_cast h2.trans this
    linarith
  have tI : ∀ t ∈ Icc (a : ℝ) b, Interval.Mem t (Formula.toR ⟨a, b⟩) := fun t ht => ht
  have hgb' : gronwallBound δ K ε ((b : ℝ) - a) ≤ e := by
    have := gronwallBound_le_gbUp (h := b - a) hδ hK hε
    push_cast at this
    exact this.trans (by exact_mod_cast hgb)
  have key := ODE.tube_bound (F := field fs p) (x := x) (y0 := toRv y0)
    (d := toRv (dir a b y0 y1)) (δ := δ) (K := K) (ε := ε) (R := R) hab'
    (by exact_mod_cast hδ) (by exact_mod_cast hK) (by exact_mod_cast hε) ?_ ?_
    (hgb'.trans_lt (by exact_mod_cast heR)) hc hx (by simpa [toRv] using h0)
  · intro t ht
    refine (key t ht).trans (le_trans ?_ hgb')
    exact gronwallBound_mono (by exact_mod_cast hδ) (by exact_mod_cast hε)
      (by exact_mod_cast hK) (by linarith [ht.2])
  · -- defect
    intro t ht
    refine (pi_norm_le_iff_of_nonneg (by exact_mod_cast hε)).2 fun i => ?_
    have hin := inBox (fun j => line_mem hab y0 y1 0 le_rfl ht j) (tI t ht) hp
    have := defect_le hdef hin i
    simpa [field, toRv, Real.norm_eq_abs] using this
  · -- Lipschitz
    intro t ht z hz
    have hK0 : (0 : ℝ) ≤ K := by exact_mod_cast hK
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))).2 fun i => ?_
    have hzj : ∀ j, ((lowOf y0 y1 R j : ℚ) : ℝ) ≤ z j ∧ z j ≤ ((highOf y0 y1 R j : ℚ) : ℝ) := by
      intro j
      have hl := line_mem hab y0 y1 0 le_rfl ht j
      have hd : |z j - ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j| ≤ R := by
        have := norm_le_pi_norm (z - ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t) j
        simp only [Pi.sub_apply, Real.norm_eq_abs] at this
        exact this.trans hz
      have := abs_le.1 hd
      simp only [lowOf, highOf] at hl ⊢
      push_cast at hl ⊢
      constructor <;> linarith [hl.1, hl.2, this.1, this.2]
    have hyj : ∀ j, ((lowOf y0 y1 R j : ℚ) : ℝ) ≤
        ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j ∧
        ODE.line (toRv y0) (toRv (dir a b y0 y1)) a t j ≤ ((highOf y0 y1 R j : ℚ) : ℝ) :=
      fun j => line_mem hab y0 y1 R hR ht j
    have := lip_le hlip hzj hyj (tI t ht) hp i
    simpa [Real.norm_eq_abs] using this

/-- A trajectory: `N` steps between times `T 0 < … < T N` and states `Y 0, …, Y N`, with error
bounds `E i` at the times, defects `Eps i` and Lipschitz bounds `Ks i` on the steps, all checked. -/
def TrajOk {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y : ℕ → Fin n → ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  ∀ i < N, StepOk fs params (T i) (T (i + 1)) (Y i) (Y (i + 1)) (E i) (Eps i) (Ks i) R (E (i + 1))

instance {n : ℕ} (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y : ℕ → Fin n → ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOk fs params N T Y E Eps Ks R) := by
  unfold TrajOk; infer_instance

lemma times_mono {T : ℕ → ℚ} {N : ℕ} (h : ∀ i < N, T i < T (i + 1)) :
    ∀ i j, i ≤ j → j ≤ N → T i ≤ T j := by
  intro i j hij hjN
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega)).le

/-- **Every true solution that starts within `E 0` of `Y 0` stays within `E (i + 1)` of the
solver's line on every step `i`.** -/
theorem traj_bound {n : ℕ} {fs : Fin n → Formula} {params : Array (Interval ℚ)} {N : ℕ}
    {T : ℕ → ℚ} {Y : ℕ → Fin n → ℚ} {E Eps Ks : ℕ → ℚ} {R : ℚ}
    (h : TrajOk fs params N T Y E Eps Ks R) {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ E 0) :
    ∀ i < N, ∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
      ‖x t - ODE.line (toRv (Y i)) (toRv (dir (T i) (T (i + 1)) (Y i) (Y (i + 1)))) (T i) t‖ ≤
        E (i + 1) := by
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (h i hi).1
  have hmono := times_mono hT
  -- The bound at each time, by induction.
  have node : ∀ i ≤ N, ‖x (T i) - toRv (Y i)‖ ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hs := h i (by omega)
      have hsub : Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
        apply Icc_subset_Icc
        · exact_mod_cast hmono 0 i (by omega) (by omega)
        · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
      have hb := step_bound hs hp (hc.mono hsub)
        (fun t ht => hx t ⟨(hsub ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2 (hsub ⟨ht.1.trans ht.2.le,
          le_rfl⟩).2⟩) (ih (by omega)) (T (i + 1))
        ⟨by exact_mod_cast (hT i (by omega)).le, le_rfl⟩
      rwa [line_end (hT i (by omega))] at hb
  intro i hi t ht
  have hs := h i hi
  have hsub : Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  exact step_bound hs hp (hc.mono hsub)
    (fun t ht => hx t ⟨(hsub ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2 (hsub ⟨ht.1.trans ht.2.le,
      le_rfl⟩).2⟩) (node i hi.le) t ht

/-- The steps cover `[T 0, T N]`. -/
lemma cover {T : ℕ → ℚ} {t : ℝ} : ∀ N, 0 < N → (∀ i < N, T i < T (i + 1)) →
    (T 0 : ℝ) ≤ t → t ≤ T N → ∃ i < N, (T i : ℝ) ≤ t ∧ t ≤ T (i + 1)
  | 0, h, _, _, _ => absurd h (lt_irrefl 0)
  | 1, _, _, h1, h2 => ⟨0, by omega, h1, h2⟩
  | N + 2, _, hT, h1, h2 => by
    by_cases h : t ≤ T (N + 1)
    · obtain ⟨i, hi, hh⟩ := cover (N + 1) (by omega) (fun i hi => hT i (by omega)) h1 h
      exact ⟨i, by omega, hh⟩
    · exact ⟨N + 1, by omega, (not_le.1 h).le, h2⟩

/-- The limit check: on every step, the lowest value minus the error stays above `low j`, and the
highest value plus the error below `high j` (where given). -/
def LimitsOk {n : ℕ} (N : ℕ) (Y : ℕ → Fin n → ℚ) (E : ℕ → ℚ) (low high : Fin n → Option ℚ) :
    Prop :=
  ∀ i < N, ∀ j : Fin n, (∀ l ∈ low j, l ≤ lowOf (Y i) (Y (i + 1)) (E (i + 1)) j) ∧
    (∀ u ∈ high j, highOf (Y i) (Y (i + 1)) (E (i + 1)) j ≤ u)

instance {n : ℕ} (N : ℕ) (Y : ℕ → Fin n → ℚ) (E : ℕ → ℚ) (low high : Fin n → Option ℚ) :
    Decidable (LimitsOk N Y E low high) := by
  unfold LimitsOk; infer_instance

/-- **Every true solution stays within the limits at every time from `T 0` to `T N`.** -/
theorem within_limits {n : ℕ} {fs : Fin n → Formula} {params : Array (Interval ℚ)} {N : ℕ}
    (hN : 0 < N) {T : ℕ → ℚ} {Y : ℕ → Fin n → ℚ} {E Eps Ks : ℕ → ℚ} {R : ℚ}
    {low high : Fin n → Option ℚ}
    (h : TrajOk fs params N T Y E Eps Ks R) (hl : LimitsOk N Y E low high)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ E 0) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (h i hi).1
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := traj_bound h hp hc hx h0 i hi t hti
  have hd : |x t j - ODE.line (toRv (Y i)) (toRv (dir (T i) (T (i + 1)) (Y i) (Y (i + 1))))
      (T i) t j| ≤ E (i + 1) := by
    have := norm_le_pi_norm (x t - ODE.line (toRv (Y i))
      (toRv (dir (T i) (T (i + 1)) (Y i) (Y (i + 1)))) (T i) t) j
    simp only [Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.trans hb
  have hm := line_mem (hT i hi) (Y i) (Y (i + 1)) 0 le_rfl hti j
  have hd' := abs_le.1 hd
  obtain ⟨hl1, hl2⟩ := hl i hi j
  constructor
  · intro l hlj
    have := hl1 l hlj
    have c : (l : ℝ) ≤ ((lowOf (Y i) (Y (i + 1)) (E (i + 1)) j : ℚ) : ℝ) := by exact_mod_cast this
    simp only [lowOf] at c hm
    push_cast at c hm
    linarith [hm.1]
  · intro u huj
    have := hl2 u huj
    have c : ((highOf (Y i) (Y (i + 1)) (E (i + 1)) j : ℚ) : ℝ) ≤ u := by exact_mod_cast this
    simp only [highOf] at c hm
    push_cast at c hm
    linarith [hm.2]

end ODECheck

end Englib
