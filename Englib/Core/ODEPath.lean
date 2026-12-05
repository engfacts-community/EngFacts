/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ODECoord

/-!
# Trajectories drawn as parabolas

`Englib.Core.ODECheck` joins the solver's states by straight lines. A straight line cannot follow
a curve, so on a step of length `h` it misses the equation by about `h`: halving the steps only
halves the error, and accurate checks need many steps.

Here the solver also gives the state at the middle of each step, and the checker joins the three
states by a parabola. A parabola follows a smooth curve much better: it misses the equation by
about `h²`, so halving the steps divides the error by four.

The miss (the *defect*) is bounded without losing this gain: the equation along the parabola is
rewritten as a formula of the time alone (`defF`), and bounded by its value at the middle of the
step plus its slope in time times half a step (`DefectQ`). Without middle states, the checker uses
the middle of the line, and the parabola is that line.

## Main definitions

* `ODEPath.path`: the parabola through `y0`, `ym`, `y1` at the start, middle and end of a step.
* `ODEPath.defF`: the miss of the parabola, as a formula of the time.
* `ODEPath.DefectQ`: the defect check.

## Main statements

* `ODEPath.hasDerivAt_path`: the slope of the parabola.
* `ODEPath.path_mem`: **the parabola stays between its lowest and highest states, widened by a
  quarter of its bend**.
* `ODEPath.defect_le`: **what the defect check gives**.

## Tags

ordinary differential equation, quadratic interpolation, defect, second order
-/

open Set

namespace Englib

namespace ODEPath

open ODECheck ODECoord

variable {n : ℕ}

/-- The bend of the parabola: `2 y0 + 2 y1 − 4 ym` (`0` when `ym` is the middle of the line). -/
def bend (y0 ym y1 : Fin n → ℚ) : Fin n → ℚ := fun j => 2 * y0 j + 2 * y1 j - 4 * ym j

/-- Where `t` lies in the step, from `0` at `a` to `1` at `b`. -/
noncomputable def frac (a b : ℚ) (t : ℝ) : ℝ := (t - a) / ((b : ℝ) - a)

/-- The parabola through `y0`, `ym`, `y1` at the start, middle and end of the step:
`y0 + s (y1 − y0) + s (s − 1) c`, with `s = frac a b t` and `c` the bend. -/
noncomputable def path (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (t : ℝ) : Fin n → ℝ := fun j =>
  y0 j + frac a b t * (y1 j - y0 j) + frac a b t * (frac a b t - 1) * bend y0 ym y1 j

/-- The slope of the parabola: `((y1 − y0) + (2 s − 1) c) / (b − a)`. -/
noncomputable def path' (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (t : ℝ) : Fin n → ℝ := fun j =>
  ((y1 j - y0 j) + (2 * frac a b t - 1) * bend y0 ym y1 j) / ((b : ℝ) - a)

lemma hasDerivAt_frac (a b : ℚ) (t : ℝ) :
    HasDerivAt (frac a b) (1 / ((b : ℝ) - a)) t := by
  have := ((hasDerivAt_id t).sub_const (a : ℝ)).div_const ((b : ℝ) - a)
  change HasDerivAt (fun x => (x - (a : ℝ)) / ((b : ℝ) - a)) _ t
  simpa using this

/-- **The slope of the parabola.** -/
lemma hasDerivAt_path {a b : ℚ} (hab : a < b) (y0 ym y1 : Fin n → ℚ) (t : ℝ) :
    HasDerivAt (path a b y0 ym y1) (path' a b y0 ym y1 t) t := by
  have hh : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  refine hasDerivAt_pi.2 fun j => ?_
  have hs := hasDerivAt_frac a b t
  have h := ((hs.const_mul ((y1 j : ℝ) - y0 j)).const_add (y0 j : ℝ)).add
    ((hs.mul (hs.sub_const 1)).mul_const (bend y0 ym y1 j : ℝ))
  convert h using 1
  · funext x; simp only [path, Pi.add_apply, Pi.mul_apply]; ring
  · simp only [path']; field_simp; ring

lemma continuous_path (a b : ℚ) (y0 ym y1 : Fin n → ℚ) : Continuous (path a b y0 ym y1) := by
  unfold path frac; fun_prop

lemma path_start (a b : ℚ) (y0 ym y1 : Fin n → ℚ) :
    path a b y0 ym y1 a = toRv y0 := by
  funext j; simp only [path, frac, sub_self, zero_div, zero_mul, add_zero, toRv]

lemma path_end {a b : ℚ} (hab : a < b) (y0 ym y1 : Fin n → ℚ) :
    path a b y0 ym y1 b = toRv y1 := by
  have hh : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  funext j; simp [path, frac, toRv, div_self hh]

/-- A low bound of the parabola on the step, minus `r`: the lower end, minus a quarter of the bend
when the parabola bends up (it can then dip below its ends). -/
def lowQ (y0 ym y1 : Fin n → ℚ) (r : ℚ) : Fin n → ℚ := fun j =>
  min (y0 j) (y1 j) - max (bend y0 ym y1 j) 0 / 4 - r

/-- A high bound of the parabola on the step, plus `r`: the higher end, plus a quarter of the bend
when the parabola bends down (it can then rise above its ends). -/
def highQ (y0 ym y1 : Fin n → ℚ) (r : ℚ) : Fin n → ℚ := fun j =>
  max (y0 j) (y1 j) + max (-bend y0 ym y1 j) 0 / 4 + r

/-- **On the step, the parabola stays between its lower and higher end, widened by a quarter of
its bend on the side it bends to.** -/
lemma path_mem {a b : ℚ} (hab : a < b) (y0 ym y1 : Fin n → ℚ) {r : ℚ} (hr : 0 ≤ r) {t : ℝ}
    (ht : t ∈ Icc (a : ℝ) b) (j : Fin n) :
    ((lowQ y0 ym y1 r j : ℚ) : ℝ) ≤ path a b y0 ym y1 t j ∧
      path a b y0 ym y1 t j ≤ ((highQ y0 ym y1 r j : ℚ) : ℝ) := by
  have hh : (0 : ℝ) < b - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  set s := frac a b t with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith [ht.1]) hh.le
  have s1 : s ≤ 1 := by rw [hs, frac, div_le_one hh]; linarith [ht.2]
  set c : ℝ := (bend y0 ym y1 j : ℝ)
  have u1 : -(1 / 4) ≤ s * (s - 1) := by nlinarith [sq_nonneg (s - 1 / 2)]
  have u2 : s * (s - 1) ≤ 0 := by nlinarith
  have hq' : -(max c 0 / 4) ≤ s * (s - 1) * c ∧ s * (s - 1) * c ≤ max (-c) 0 / 4 := by
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left hc, max_eq_right (by linarith)]
      constructor <;> nlinarith
    · rw [max_eq_right hc, max_eq_left (by linarith)]
      constructor <;> nlinarith
  have e : path a b y0 ym y1 t j = (1 - s) * y0 j + s * y1 j + s * (s - 1) * c := by
    simp only [path, ← hs]; ring
  rw [e]
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  simp only [lowQ, highQ]
  push_cast
  constructor
  · have h1 := min_le_left ((y0 j : ℚ) : ℝ) (y1 j)
    have h2 := min_le_right ((y0 j : ℚ) : ℝ) (y1 j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_le_mul_of_nonneg_left h2 s0]
  · have h1 := le_max_left ((y0 j : ℚ) : ℝ) (y1 j)
    have h2 := le_max_right ((y0 j : ℚ) : ℝ) (y1 j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_le_mul_of_nonneg_left h2 s0]

/-! ### The miss of the parabola, as a formula of the time -/

/-- `frac a b t` as a formula of input `n` (the time). -/
def fracF (n : ℕ) (a b : ℚ) : Formula := .mul (.const (1 / (b - a))) (.sub (.var n) (.const a))

/-- Value `j` of the parabola as a formula of the time. -/
def pathF (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (j : Fin n) : Formula :=
  .add (.add (.const (y0 j)) (.mul (fracF n a b) (.const (y1 j - y0 j))))
    (.mul (.mul (fracF n a b) (.sub (fracF n a b) (.const 1))) (.const (bend y0 ym y1 j)))

/-- Value `j` of the slope of the parabola as a formula of the time. -/
def pathF' (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (j : Fin n) : Formula :=
  .mul (.const (1 / (b - a))) (.add (.const (y1 j - y0 j))
    (.mul (.sub (.mul (.const 2) (fracF n a b)) (.const 1)) (.const (bend y0 ym y1 j))))

/-- The inputs along the parabola: state value `j` becomes value `j` of the parabola. -/
def along (a b : ℚ) (y0 ym y1 : Fin n → ℚ) : ℕ → Formula := fun j =>
  if h : j < n then pathF a b y0 ym y1 ⟨j, h⟩ else .var j

/-- **The miss of the parabola in equation `i`**, as a formula of the time (and parameters):
`Fᵢ(t, y(t)) − yᵢ'(t)`. -/
def defF (fs : Fin n → Formula) (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (i : Fin n) : Formula :=
  .sub ((fs i).subst (along a b y0 ym y1)) (pathF' a b y0 ym y1 i)

lemma eval_fracF (a b : ℚ) (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (fracF n a b).eval (env n w t p) = frac a b t := by
  simp [fracF, Formula.eval, env, frac, div_eq_inv_mul]

lemma env_along (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (fun j => (along a b y0 ym y1 j).eval (env n w t p)) = env n (path a b y0 ym y1 t) t p := by
  funext j
  by_cases h : j < n
  · simp only [along, h, dite_true, pathF, Formula.eval, eval_fracF, env, path]
    push_cast; ring
  · simp [along, h, Formula.eval, env]

/-- **The formula `defF` is the miss of the parabola.** -/
lemma eval_defF (fs : Fin n → Formula) (a b : ℚ) (y0 ym y1 : Fin n → ℚ) (i : Fin n)
    (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (defF fs a b y0 ym y1 i).eval (env n w t p) =
      field fs p t (path a b y0 ym y1 t) i - path' a b y0 ym y1 t i := by
  simp only [defF, Formula.eval, Formula.eval_subst, env_along, field, pathF', eval_fracF, path']
  push_cast
  ring

/-- The ranges used for the defect: the state values at `0` (they no longer appear), the given
time range, and the parameters. -/
def tbox (n : ℕ) (tI : Interval ℚ) (params : Array (Interval ℚ)) : Array (Interval ℚ) :=
  box n (fun _ => 0) (fun _ => 0) tI params

/-- The defect check for equation `i`: at the middle of the step the miss lies in `J`, its slope
in time on the step lies in `S`, and `|J| + |S| (b − a) / 2 ≤ ε`. -/
def DefectAtQ (f : Formula) (n : ℕ) (a b : ℚ) (params : Array (Interval ℚ)) (ε : ℚ) : Prop :=
  match Formula.enclose (tbox n ⟨(a + b) / 2, (a + b) / 2⟩ params) f,
    Formula.slope (tbox n ⟨a, b⟩ params) n f with
  | some J, some S => absHi (some J) + absHi (some S) * ((b - a) / 2) ≤ ε
  | _, _ => False

instance (f : Formula) (n : ℕ) (a b : ℚ) (params : Array (Interval ℚ)) (ε : ℚ) :
    Decidable (DefectAtQ f n a b params ε) := by
  unfold DefectAtQ; split <;> infer_instance

/-- The defect check of a step: every equation misses by at most `ε`. -/
def DefectQ (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym y1 : Fin n → ℚ) (ε : ℚ) : Prop :=
  ∀ i, DefectAtQ (defF fs a b y0 ym y1 i) n a b params ε

instance (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym y1 : Fin n → ℚ) (ε : ℚ) : Decidable (DefectQ fs params a b y0 ym y1 ε) := by
  unfold DefectQ; infer_instance

lemma env_update (w : Fin n → ℝ) (t s : ℝ) (p : ℕ → ℝ) :
    env n w s p = Function.update (env n w t p) n s := by
  funext j
  by_cases h : j = n
  · subst h; simp [env]
  · rw [Function.update_of_ne h]
    simp only [env]
    split_ifs <;> rfl

/-- **What the defect check gives**: on the step, for parameters in their ranges, the parabola
misses equation `i` by at most `ε`. -/
lemma defect_le {fs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym y1 : Fin n → ℚ} {ε : ℚ} (h : DefectQ fs params a b y0 ym y1 ε) {p : ℕ → ℝ}
    (hp : ParamsIn params p) {t : ℝ} (ht : t ∈ Icc (a : ℝ) b) (i : Fin n) :
    |field fs p t (path a b y0 ym y1 t) i - path' a b y0 ym y1 t i| ≤ ε := by
  have hi := h i
  unfold DefectAtQ at hi
  split at hi
  · rename_i J S hJ hS
    set f := defF fs a b y0 ym y1 i
    set m : ℝ := (((a + b) / 2 : ℚ) : ℝ)
    have hz : ∀ j : Fin n, ((0 : ℚ) : ℝ) ≤ (0 : Fin n → ℝ) j ∧ (0 : Fin n → ℝ) j ≤ ((0 : ℚ) : ℝ) :=
      fun j => by simp
    have hab : (a : ℝ) ≤ b := ht.1.trans ht.2
    have hmI : Interval.Mem m (Formula.toR ⟨a, b⟩) := by
      constructor <;> simp only [m, Formula.toR] <;> push_cast <;> linarith
    have hm1 := inBox (tI := ⟨(a + b) / 2, (a + b) / 2⟩) hz
      (t := m) ⟨le_rfl, le_rfl⟩ hp
    have hm2 := inBox (tI := ⟨a, b⟩) hz hmI hp
    have ht2 := inBox (tI := ⟨a, b⟩) hz (t := t) ht hp
    have hJm := Formula.mem_enclose hm1 f hJ
    rw [env_update _ m t p] at ht2
    rw [env_update _ m m p] at hm2
    obtain ⟨σ, hσ, e⟩ := Formula.slope_mem hm2 ht2 f hS
    rw [← env_update, ← env_update] at e
    have hσ' := abs_le_absHi hσ
    have hJ' : |f.eval (env n 0 m p)| ≤ (absHi (some J) : ℝ) := abs_le_absHi hJm
    have htm : |t - m| ≤ ((b : ℝ) - a) / 2 := by
      rw [abs_le]; simp only [m]; push_cast; constructor <;> linarith [ht.1, ht.2]
    have hi' : ((absHi (some J) + absHi (some S) * ((b - a) / 2) : ℚ) : ℝ) ≤ ε := by
      exact_mod_cast hi
    push_cast at hi'
    rw [← eval_defF fs a b y0 ym y1 i 0 t p]
    have e2 : f.eval (env n 0 t p) = f.eval (env n 0 m p) + σ * (t - m) := by linarith
    rw [e2]
    calc |f.eval (env n 0 m p) + σ * (t - m)| ≤ |f.eval (env n 0 m p)| + |σ| * |t - m| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (absHi (some J) : ℝ) + (absHi (some S) : ℝ) * (((b : ℝ) - a) / 2) := by
          gcongr
          exact (abs_nonneg σ).trans hσ'
      _ ≤ ε := hi'
  · exact hi.elim

/-! ### Steps on parabolas -/

/-- The checks of one step on a parabola, errors measured by their largest value: start error
`δ > 0`, defect `ε`, rate `K` (any sign), tube radius `R`, end error `e`. -/
def StepOkQ (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym y1 : Fin n → ℚ) (δ ε K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧ DefectQ fs params a b y0 ym y1 ε ∧
    RateOk fs (box n (lowQ y0 ym y1 R) (highQ y0 ym y1 R) ⟨a, b⟩ params) K ∧
    gbUp δ K ε (b - a) ≤ e ∧ δ < R ∧ e < R

instance (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ) (y0 ym y1 : Fin n → ℚ)
    (δ ε K R e : ℚ) : Decidable (StepOkQ fs params a b y0 ym y1 δ ε K R e) := by
  unfold StepOkQ; infer_instance

/-- The same, errors measured as one length (for the system in new coordinates): defect `ε` in
each value, so `n ε` as a length, and the rate of `ODECoord.RateOkE`. -/
def StepOkQE (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym y1 : Fin n → ℚ) (δ ε K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧ DefectQ gs params a b y0 ym y1 ε ∧
    RateOkE gs (box n (lowQ y0 ym y1 R) (highQ y0 ym y1 R) ⟨a, b⟩ params) K ∧
    gbUp δ K (n * ε) (b - a) ≤ e ∧ δ < R ∧ e < R

instance (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ) (y0 ym y1 : Fin n → ℚ)
    (δ ε K R e : ℚ) : Decidable (StepOkQE gs params a b y0 ym y1 δ ε K R e) := by
  unfold StepOkQE; infer_instance

/-- A state within `R` of the parabola (in every value) lies in the box of the rate check. -/
lemma near_mem {a b : ℚ} (hab : a < b) (y0 ym y1 : Fin n → ℚ) {R : ℚ} {t : ℝ}
    (ht : t ∈ Icc (a : ℝ) b) {z : Fin n → ℝ}
    (hz : ∀ j, |z j - path a b y0 ym y1 t j| ≤ R) (j : Fin n) :
    ((lowQ y0 ym y1 R j : ℚ) : ℝ) ≤ z j ∧ z j ≤ ((highQ y0 ym y1 R j : ℚ) : ℝ) := by
  have hl := path_mem hab y0 ym y1 le_rfl ht j
  have := abs_le.1 (hz j)
  simp only [lowQ, highQ] at hl ⊢
  push_cast at hl ⊢
  constructor <;> linarith [hl.1, hl.2, this.1, this.2]

/-- **On a checked step, every true solution that starts within `δ` (in every value) stays within
`max δ e` of the parabola, and ends within `e` of the last state.** -/
theorem step_boundQ {fs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym y1 : Fin n → ℚ} {δ ε K R e : ℚ} (h : StepOkQ fs params a b y0 ym y1 δ ε K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p) {x : ℝ → Fin n → ℝ}
    (hc : ContinuousOn x (Icc (a : ℝ) b))
    (hx : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x a - toRv y0‖ ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b, ‖x t - path a b y0 ym y1 t‖ ≤ max δ e) ∧ ‖x b - toRv y1‖ ≤ e := by
  obtain ⟨hab, hδ, hε, hdef, hrate, hgb, hδR, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by linarith
  have tI : ∀ t ∈ Icc (a : ℝ) b, Interval.Mem t (Formula.toR ⟨a, b⟩) := fun t ht => ht
  have hgb' : gronwallBound δ K ε ((b : ℝ) - a) ≤ e := by
    have := gronwallBound_le_gbUp (K := K) (h := b - a) hδ.le hε
    push_cast at this
    exact this.trans (by exact_mod_cast hgb)
  have hmax : ∀ t ∈ Icc (a : ℝ) b, gronwallBound δ K ε (t - a) ≤ max (δ : ℝ) e := by
    intro t ht
    refine (ODE.gronwallBound_le_max (by linarith [ht.1]) (by linarith [ht.2] :
      t - a ≤ (b : ℝ) - a)).trans ?_
    exact max_le_max le_rfl hgb'
  have hmR : max (δ : ℝ) e < R := by
    rw [max_lt_iff]; constructor <;> exact_mod_cast (by assumption : _ < R)
  have key := ODE.tube_bound_max_path (F := field fs p) (x := x) (y := path a b y0 ym y1)
    (y' := path' a b y0 ym y1) (δ := δ) (μ := K) (ε := ε) (R := R) (R' := max (δ : ℝ) e) hab'
    (continuous_path a b y0 ym y1).continuousOn
    (fun t _ => (hasDerivAt_path hab y0 ym y1 t).hasDerivWithinAt)
    (by exact_mod_cast hδ) (by exact_mod_cast hε) ?_ ?_ hmax hmR hc hx
    (by rw [path_start]; exact h0)
  · refine ⟨fun t ht => ?_, ?_⟩
    · have := (key t ht).trans (hmax t ht)
      simpa only [Rat.cast_max] using this
    · have := (key b ⟨hab', le_rfl⟩).trans hgb'
      rwa [path_end hab] at this
  · intro t ht
    refine (pi_norm_le_iff_of_nonneg (by exact_mod_cast hε)).2 fun i => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact defect_le hdef hp ht i
  · intro t ht z hz i hi'
    have hzj := near_mem hab y0 ym y1 ht (fun j => by
      have := norm_le_pi_norm (z - path a b y0 ym y1 t) j
      rw [Real.norm_eq_abs, Pi.sub_apply] at this
      exact this.trans hz)
    exact rate_le hrate hzj (fun j => path_mem hab y0 ym y1 hR ht j) (tI t ht) hp i hi'

/-- **The same, errors measured as one length.** -/
theorem step_boundQE {gs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym y1 : Fin n → ℚ} {δ ε K R e : ℚ} (h : StepOkQE gs params a b y0 ym y1 δ ε K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p) {w : ℝ → Fin n → ℝ}
    (hc : ContinuousOn w (Icc (a : ℝ) b))
    (hw : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt w (field gs p t (w t)) (Ici t) t)
    (h0 : ODE.en (w a - toRv y0) ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b, ODE.en (w t - path a b y0 ym y1 t) ≤ max δ e) ∧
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
  have key := ODE.tube_bound_en_path (F := field gs p) (x := w) (y := path a b y0 ym y1)
    (y' := path' a b y0 ym y1) (δ := δ) (μ := K) (ε := ((n * ε : ℚ) : ℝ)) (R := R)
    (R' := max (δ : ℝ) e) hab' (continuous_path a b y0 ym y1).continuousOn
    (fun t _ => (hasDerivAt_path hab y0 ym y1 t).hasDerivWithinAt)
    (by exact_mod_cast hδ) (by exact_mod_cast hnε) ?_ ?_ hmax hmR hc hw
    (by rw [path_start]; exact h0)
  · refine ⟨fun t ht => ?_, ?_⟩
    · have := (key t ht).trans (hmax t ht)
      simpa only [Rat.cast_max] using this
    · have := (key b ⟨hab', le_rfl⟩).trans hgb'
      rwa [path_end hab] at this
  · intro t ht
    refine (ODE.en_le_sum _).trans ?_
    calc ∑ i, |(field gs p t (path a b y0 ym y1 t) - path' a b y0 ym y1 t) i|
        ≤ ∑ _i : Fin n, (ε : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Pi.sub_apply]; exact defect_le hdef hp ht i
      _ = ((n * ε : ℚ) : ℝ) := by simp
  · intro t ht z hz
    have hzj := near_mem hab y0 ym y1 ht (fun j => by
      have := ODE.abs_le_en (z - path a b y0 ym y1 t) j
      rw [Pi.sub_apply] at this
      exact this.trans hz)
    exact rateE_le hrate hzj (fun j => path_mem hab y0 ym y1 hR ht j) (tI t ht) hp

/-- The parabola commutes with a matrix: the parabola of `M y` is `M` times the parabola of `y`. -/
lemma path_mvQ (a b : ℚ) (M : Fin n → Fin n → ℚ) (y0 ym y1 : Fin n → ℚ) (t : ℝ) :
    path a b (mvQ M y0) (mvQ M ym) (mvQ M y1) t = mv M (path a b y0 ym y1 t) := by
  funext i
  simp only [path, bend, mvQ, mv]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Trajectories of parabolas -/

/-- A trajectory of parabolas, errors measured by their largest value: times `T`, states `Y`,
middle states `M`, start error `δ ≤ E 0`, and every step checked. -/
def TrajOkQ (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  δ ≤ E 0 ∧ ∀ i < N, StepOkQ fs params (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) (E i) (Eps i)
    (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkQ fs params N T Y M δ E Eps Ks R) := by
  unfold TrajOkQ; infer_instance

/-- A trajectory of parabolas in new coordinates `x = P w`, `w = Q x`: `P Q = I`, the start error
`δ` of the state becomes `allAbs Q · δ ≤ E 0`, and every step is checked in the new coordinates. -/
def TrajOkQE (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  IsInv P Q ∧ allAbs Q * δ ≤ E 0 ∧
    ∀ i < N, StepOkQE (Gs P Q fs) params (T i) (T (i + 1)) (mvQ Q (Y i)) (mvQ Q (M i))
      (mvQ Q (Y (i + 1))) (E i) (Eps i) (Ks i) R (E (i + 1))

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M : ℕ → Fin n → ℚ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkQE fs P Q params N T Y M δ E Eps Ks R) := by
  unfold TrajOkQE; infer_instance

/-- The limit check: on step `i`, value `j` of the parabola, widened by `w j` times the step's
error, stays within the limits (`w j = 1` for the largest value, `rowAbs P j` in new
coordinates). -/
def LimitsOkQ (w : Fin n → ℚ) (N : ℕ) (Y M : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowQ (Y i) (M i) (Y (i + 1)) (w j * stepErr E i) j) ∧
    (∀ u ∈ high j, highQ (Y i) (M i) (Y (i + 1)) (w j * stepErr E i) j ≤ u)

instance (w : Fin n → ℚ) (N : ℕ) (Y M : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Decidable (LimitsOkQ w N Y M E low high) := by
  unfold LimitsOkQ; infer_instance

/-- From the error on a step to the limits: if value `j` is within `w j` times the step's error of
the parabola, the limit check keeps it within the limits. -/
lemma limits_of_near {w : Fin n → ℚ} {N : ℕ} {T : ℕ → ℚ} {Y M : ℕ → Fin n → ℚ} {E : ℕ → ℚ}
    {low high : Fin n → Option ℚ} (hl : LimitsOkQ w N Y M E low high) {i : ℕ} (hi : i < N)
    (hab : T i < T (i + 1)) {t : ℝ} (ht : t ∈ Icc (T i : ℝ) (T (i + 1))) (j : Fin n) {v : ℝ}
    (hv : |v - path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t j| ≤
      ((w j * stepErr E i : ℚ) : ℝ)) :
    (∀ l ∈ low j, (l : ℝ) ≤ v) ∧ (∀ u ∈ high j, v ≤ u) := by
  have hm := path_mem hab (Y i) (M i) (Y (i + 1)) (le_rfl : (0 : ℚ) ≤ 0) ht j
  have hv' := abs_le.1 hv
  obtain ⟨hl1, hl2⟩ := hl i hi j
  simp only [lowQ, highQ] at hm hl1 hl2
  push_cast at hm hv'
  constructor
  · intro l hlj
    have c : (l : ℝ) ≤ ((min (Y i j) (Y (i + 1) j) - max (bend (Y i) (M i) (Y (i + 1)) j) 0 / 4 -
        w j * stepErr E i : ℚ) : ℝ) := by exact_mod_cast hl1 l hlj
    push_cast at c
    linarith [hm.1]
  · intro u huj
    have c : ((max (Y i j) (Y (i + 1) j) + max (-bend (Y i) (M i) (Y (i + 1)) j) 0 / 4 +
        w j * stepErr E i : ℚ) : ℝ) ≤ u := by exact_mod_cast hl2 u huj
    push_cast at c
    linarith [hm.2]

/-- **Every true solution that starts within `δ` of the first state (in every value) stays within
the limits at every time from `T 0` to `T N`** (errors measured by their largest value). -/
theorem within_limitsQ {fs : Fin n → Formula} {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N)
    {T : ℕ → ℚ} {Y M : ℕ → Fin n → ℚ} {δ : ℚ} {E Eps Ks : ℕ → ℚ} {R : ℚ}
    {low high : Fin n → Option ℚ} (h : TrajOkQ fs params N T Y M δ E Eps Ks R)
    (hl : LimitsOkQ (fun _ => 1) N Y M E low high) {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hδE, hs⟩ := h
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (hs i hi).1
  have hmono := times_mono hT
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ‖x (T i) - toRv (Y i)‖ ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
        ‖x t - path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t‖ ≤ max (E i) (E (i + 1))) ∧
      ‖x (T (i + 1)) - toRv (Y (i + 1))‖ ≤ E (i + 1) := fun i hi hstart =>
    step_boundQ (hs i hi) hp (hc.mono (hsub i hi))
      (fun t ht => hx t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i ≤ N, ‖x (T i) - toRv (Y i)‖ ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact h0.trans (by exact_mod_cast hδE)
    | succ i ih => intro hi; exact (stepAt i (by omega) (ih (by omega))).2
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi.le)).1 t hti
  refine limits_of_near hl hi (hT i hi) hti j ?_
  have := norm_le_pi_norm (x t - path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t) j
  rw [Real.norm_eq_abs, Pi.sub_apply] at this
  refine this.trans (hb.trans ?_)
  simp [stepErr]

/-- **In new coordinates: every true solution that starts within `δ` of the first state (in every
value) stays within the limits at every time from `T 0` to `T N`.** -/
theorem within_limitsQE {fs : Fin n → Formula} {P Q : Fin n → Fin n → ℚ}
    {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N) {T : ℕ → ℚ} {Y M : ℕ → Fin n → ℚ}
    {δ : ℚ} {E Eps Ks : ℕ → ℚ} {R : ℚ} {low high : Fin n → Option ℚ}
    (h : TrajOkQE fs P Q params N T Y M δ E Eps Ks R) (hl : LimitsOkQ (rowAbs P) N Y M E low high)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hinv, hE0, hs⟩ := h
  set w : ℝ → Fin n → ℝ := fun u => mv Q (x u) with hw
  set Yw : ℕ → Fin n → ℚ := fun i => mvQ Q (Y i) with hYw
  set Mw : ℕ → Fin n → ℚ := fun i => mvQ Q (M i) with hMw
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
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ODE.en (w (T i) - toRv (Yw i)) ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
        ODE.en (w t - path (T i) (T (i + 1)) (Yw i) (Mw i) (Yw (i + 1)) t) ≤
          max (E i) (E (i + 1))) ∧
      ODE.en (w (T (i + 1)) - toRv (Yw (i + 1))) ≤ E (i + 1) := fun i hi hstart =>
    step_boundQE (hs i hi) hp (hwc.mono (hsub i hi))
      (fun t ht => hwd t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i ≤ N, ODE.en (w (T i) - toRv (Yw i)) ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact hw0
    | succ i ih => intro hi; exact (stepAt i (by omega) (ih (by omega))).2
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi.le)).1 t hti
  refine limits_of_near hl hi (hT i hi) hti j ?_
  -- Back in the state: `x = P w`, and `P` times the parabola in `w` is the parabola in `x`.
  set g := w t - path (T i) (T (i + 1)) (Yw i) (Mw i) (Yw (i + 1)) t with hg
  have hx' : x t = mv P (w t) := (mv_mv hinv (x t)).symm
  have hpath : mv P (path (T i) (T (i + 1)) (Yw i) (Mw i) (Yw (i + 1)) t) =
      path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t := by
    rw [hYw, hMw, path_mvQ, mv_mv hinv]
  have e2 : x t j - path (T i) (T (i + 1)) (Y i) (M i) (Y (i + 1)) t j = mv P g j := by
    rw [hx', ← hpath, hg, mv_sub]; rfl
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

end ODEPath

end Englib
