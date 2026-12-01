/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Rat.Cast.Order

/-!
# Discounted cash flow: net present value and internal rate of return

Engineering decisions (retrofits, energy systems, maintenance) are compared
by discounting their cash flows. With cash flows `c 0, …, c (n−1)` at the
ends of periods `0, …, n−1` (`c 0` is today, usually the investment) and a
discount rate `r > −1`,

`NPV(r) = Σₜ c t / (1 + r)ᵗ`.

The internal rate of return is a rate with `NPV = 0`. Finding it is
iterative (bisection, Newton), but **checking** a claim about it is exact:
with rational cash flows and rational rates, `NPV` is rational.

## Main definitions

* `npv r c`.
* `Conventional c`: an outlay `c 0 < 0` followed by non-negative cash flows,
  not all zero (decidable).

## Main statements

* `npv_continuousOn`: `NPV` is continuous on `r > −1` (over `ℝ`).
* `exists_irr`: if `NPV(lo) > 0 > NPV(hi)` with `−1 < lo < hi`, an IRR exists
  in `(lo, hi)` (intermediate value theorem).
* `Conventional.npv_strictAntiOn`: for conventional cash flows `NPV` is
  strictly decreasing on `r > −1`; hence the IRR is unique
  (`Conventional.irr_unique`) and `NPV(r) > 0 ↔ r < IRR`
  (`Conventional.npv_pos_iff`): the project is profitable at rate `r`
  exactly when `r` is below its IRR.
* `npv_cast`: `NPV` commutes with casting `ℚ → ℝ`.

## Implementation notes

End-of-period cash flows, a constant rate, no taxes, inflation or
uncertainty. Cash flows with several sign changes may have several IRRs (or
none); the uniqueness results need `Conventional`.

## References

* EN 15459-1:2017, *Energy performance of buildings — Economic evaluation
  procedure for energy systems in buildings* (global cost method).

## Tags

net present value, internal rate of return, discounting, life-cycle cost
-/

open Finset Set

namespace EngFacts

variable {K : Type} {n : ℕ}

/-- Net present value of the cash flows `c` at the rate `r`. -/
def npv [Field K] (r : K) (c : Fin n → K) : K := ∑ t, c t / (1 + r) ^ (t : ℕ)

/-- Conventional cash flows: an outlay at `t = 0`, then non-negative cash
flows, at least one positive. -/
def Conventional [Field K] [LinearOrder K] (c : Fin n → K) : Prop :=
  (∃ h : 0 < n, c ⟨0, h⟩ < 0) ∧ (∀ t : Fin n, (t : ℕ) ≠ 0 → 0 ≤ c t) ∧
    ∃ t : Fin n, (t : ℕ) ≠ 0 ∧ 0 < c t

instance [Field K] [LinearOrder K] (c : Fin n → K) : Decidable (Conventional c) := by
  unfold Conventional; infer_instance

/-- `NPV` commutes with casting `ℚ → ℝ`. -/
theorem npv_cast (r : ℚ) (c : Fin n → ℚ) :
    npv (r : ℝ) (fun t => (c t : ℝ)) = ((npv r c : ℚ) : ℝ) := by
  simp [npv]

/-- `NPV` is continuous on `r > −1`. -/
theorem npv_continuousOn (c : Fin n → ℝ) : ContinuousOn (fun r => npv r c) (Ioi (-1)) := by
  unfold npv
  refine continuousOn_finsetSum _ fun t _ => ?_
  refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow _) ?_
  intro r hr
  exact pow_ne_zero _ (by simp only [Set.mem_Ioi] at hr; linarith)

/-- **Existence of an IRR in a bracket**: if `NPV(lo) > 0 > NPV(hi)` with
`−1 < lo < hi`, some `r ∈ (lo, hi)` has `NPV(r) = 0`. -/
theorem exists_irr (c : Fin n → ℝ) {lo hi : ℝ} (hlo : -1 < lo) (hlh : lo < hi)
    (h1 : 0 < npv lo c) (h2 : npv hi c < 0) : ∃ r ∈ Ioo lo hi, npv r c = 0 := by
  have hc : ContinuousOn (fun r => npv r c) (Icc lo hi) :=
    (npv_continuousOn c).mono fun r hr => by simp only [Set.mem_Ioi]; linarith [hr.1]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hlh.le hc ⟨h2, h1⟩
  exact ⟨r, hr, hr0⟩

/-- For conventional cash flows, `NPV` is strictly decreasing on `r > −1`. -/
theorem Conventional.npv_strictAntiOn {c : Fin n → ℝ} (h : Conventional c) :
    StrictAntiOn (fun r => npv r c) (Ioi (-1)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have hpa : 0 < 1 + a := by linarith
  have hpb : 0 < 1 + b := by linarith
  have hlt : 1 + a < 1 + b := by linarith
  obtain ⟨-, hnn, t₀, ht₀, hpos⟩ := h
  simp only [npv]
  refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t₀, mem_univ _, ?_⟩
  · by_cases ht : (t : ℕ) = 0
    · simp [ht]
    · exact div_le_div_of_nonneg_left (hnn t ht) (pow_pos hpa _)
        (pow_le_pow_left₀ hpa.le hlt.le _)
  · exact div_lt_div_of_pos_left hpos (pow_pos hpa _) (pow_lt_pow_left₀ hlt hpa.le ht₀)

/-- For conventional cash flows the IRR is unique. -/
theorem Conventional.irr_unique {c : Fin n → ℝ} (h : Conventional c) {r₁ r₂ : ℝ}
    (h₁ : -1 < r₁) (h₂ : -1 < r₂) (e₁ : npv r₁ c = 0) (e₂ : npv r₂ c = 0) : r₁ = r₂ :=
  h.npv_strictAntiOn.injOn h₁ h₂ (e₁.trans e₂.symm)

/-- For conventional cash flows with IRR `r*`, the project is profitable at
rate `r` exactly when `r < r*`. -/
theorem Conventional.npv_pos_iff {c : Fin n → ℝ} (h : Conventional c) {r irr : ℝ}
    (hr : -1 < r) (hirr : -1 < irr) (e : npv irr c = 0) : 0 < npv r c ↔ r < irr := by
  constructor
  · intro hp
    by_contra hge
    rcases (not_lt.1 hge).lt_or_eq with hlt | heq
    · have := h.npv_strictAntiOn hirr hr hlt
      simp only [e] at this; linarith
    · subst heq; linarith
  · intro hlt
    have := h.npv_strictAntiOn hr hirr hlt
    simpa [e] using this

end EngFacts
