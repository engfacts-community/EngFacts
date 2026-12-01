/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential functions on step maps

Many engineering and computing arguments follow one pattern: a quantity of
the state (a potential, an energy, a Lyapunov function, a ranking function)
changes in a controlled way at every step of a map `f : X → X`, and summing
or iterating gives a bound on the whole run.

* **Additive (amortised) form**: if every step has cost `c x` with
  `c x + V (f x) ≤ V x`, the total cost of `n` steps is at most
  `V x₀ − V (fⁿ x₀)` (the potential method of amortised analysis). With
  `V ≥ 0`, it is at most `V x₀`.
* **Ranking form**: a potential that decreases by at least `Δ > 0` while a
  loop condition holds and stays positive there bounds the number of
  iterations: `(n − 1) Δ < V x₀` (Floyd's termination argument with a
  quantitative bound).
* **Multiplicative (contraction) form**: `V (f x) ≤ ρ V x` with `ρ ≥ 0`
  gives `V (fⁿ x) ≤ ρⁿ V x` (exponential decay of a Lyapunov function).

These are the steps behind loop and cost bounds of programs (WCET analysis)
as much as behind stability of controllers and decay of vibrations.

## Main statements

* `Potential.sum_cost_le`, `Potential.sum_cost_le_of_nonneg`: amortised bounds,
  guarded by a condition that holds along the run.
* `Potential.ranking_bound`: iteration bound from a ranking potential.
* `Potential.contraction`: geometric decay.

## References

* [R. W. Floyd, *Assigning meanings to programs*][floyd1967]
* [R. E. Tarjan, *Amortized computational complexity*][tarjan1985]

## Tags

potential function, ranking function, amortised analysis, Lyapunov function,
termination, worst-case execution time
-/

open Finset

namespace EngFacts

namespace Potential

variable {X K : Type} (f : X → X)

section Additive

variable [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- **Amortised bound**: if `c x + V (f x) ≤ V x` whenever `cond x` holds, and
`cond` holds at the first `n` states of the run, the total cost of those
steps is at most `V x₀ − V (fⁿ x₀)`. -/
theorem sum_cost_le (cond : X → Prop) (c V : X → K)
    (h : ∀ x, cond x → c x + V (f x) ≤ V x) (x₀ : X) (n : ℕ)
    (hrun : ∀ k < n, cond (f^[k] x₀)) :
    ∑ k ∈ range n, c (f^[k] x₀) ≤ V x₀ - V (f^[n] x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih fun k hk => hrun k (by omega)
    have h2 := h _ (hrun n (by omega))
    rw [Function.iterate_succ_apply']
    calc ∑ k ∈ range n, c (f^[k] x₀) + c (f^[n] x₀)
        ≤ V x₀ - V (f^[n] x₀) + c (f^[n] x₀) := add_le_add_left h1 _
      _ ≤ V x₀ - V (f (f^[n] x₀)) := by
        have := sub_nonneg.2 h2
        have e : V x₀ - V (f (f^[n] x₀)) - (V x₀ - V (f^[n] x₀) + c (f^[n] x₀)) =
            V (f^[n] x₀) - (c (f^[n] x₀) + V (f (f^[n] x₀))) := by abel
        exact sub_nonneg.1 (e ▸ this)

/-- With a nonnegative potential, the total cost is at most `V x₀`. -/
theorem sum_cost_le_of_nonneg (cond : X → Prop) (c V : X → K)
    (h : ∀ x, cond x → c x + V (f x) ≤ V x) (hV : ∀ x, 0 ≤ V x) (x₀ : X) (n : ℕ)
    (hrun : ∀ k < n, cond (f^[k] x₀)) : ∑ k ∈ range n, c (f^[k] x₀) ≤ V x₀ :=
  le_trans (sum_cost_le f cond c V h x₀ n hrun) (sub_le_self _ (hV _))

end Additive

section Ranking

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Ranking bound**: if, while `cond` holds, `V` is positive and decreases by
at least `Δ`, then a run whose first `n ≥ 1` states satisfy `cond` has
`(n − 1) Δ < V x₀`. -/
theorem ranking_bound (cond : X → Prop) (V : X → K) (Δ : K)
    (hdec : ∀ x, cond x → V (f x) ≤ V x - Δ) (hpos : ∀ x, cond x → 0 < V x)
    (x₀ : X) (n : ℕ) (hn : 1 ≤ n) (hrun : ∀ k < n, cond (f^[k] x₀)) :
    ((n - 1 : ℕ) : K) * Δ < V x₀ := by
  have hs := sum_cost_le f cond (fun _ => Δ) V (fun x hx => by linarith [hdec x hx]) x₀ (n - 1)
    (fun k hk => hrun k (by omega))
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  have hp := hpos _ (hrun (n - 1) (by omega))
  linarith

end Ranking

section Multiplicative

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Contraction**: `V (f x) ≤ ρ V x` for all `x`, with `ρ ≥ 0`, gives
`V (fⁿ x) ≤ ρⁿ V x`. -/
theorem contraction (V : X → K) (ρ : K) (hρ : 0 ≤ ρ) (h : ∀ x, V (f x) ≤ ρ * V x) (x : X)
    (n : ℕ) : V (f^[n] x) ≤ ρ ^ n * V x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc V (f (f^[n] x)) ≤ ρ * V (f^[n] x) := h _
      _ ≤ ρ * (ρ ^ n * V x) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ * ρ ^ n * V x := by ring

end Multiplicative

end Potential

end EngFacts
