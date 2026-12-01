/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import EngFacts.Cert.Basic
import EngFacts.Economics.DiscountedCashFlow

/-!
# Cash-flow certificates (JSON)

A `cash-flow` certificate states rational cash flows `c 0, …, c (n−1)`
(end of each period, `c 0` today) and optionally a discount rate `r` and an
IRR bracket `[lo, hi]`:

```json
{ "kind": "cash-flow", "cashflows": [...],
  "discountRate": {...}, "irrBracket": [{...}, {...}] }
```

The checker computes `NPV(r)` exactly, and for a bracket verifies
`−1 < lo < hi` and `NPV(lo) > 0 > NPV(hi)`: an IRR exists in `(lo, hi)`. It
also decides whether the cash flows are conventional (an outlay, then
non-negative cash flows), in which case the IRR is unique.

## Main definitions

* `Cert.CashFlowLit`, `Cert.VerifiedCashFlow`, `Cert.verifyCashFlowJson`.

## Main statements

* `Cert.VerifiedCashFlow.irr_exists`: an IRR lies in the certified bracket.
* `Cert.VerifiedCashFlow.irr_unique`: for conventional cash flows it is the
  only IRR above `−1`.
* `Cert.VerifiedCashFlow.npv_pos_of_le_lo`: for conventional cash flows, any
  discount rate in `(−1, lo]` gives a positive NPV.

## Tags

certificate, net present value, internal rate of return, JSON
-/

open Lean

namespace EngFacts.Cert

/-- Raw (untrusted) cash-flow certificate. -/
structure CashFlowLit where
  /-- Must be `"cash-flow"`. -/
  kind : String
  /-- Cash flows at the ends of periods `0, 1, …`. -/
  cashflows : Array RatLit
  /-- Optional discount rate (e.g. `1/25` for 4 %). -/
  discountRate : Option RatLit := none
  /-- Optional IRR bracket `[lo, hi]`. -/
  irrBracket : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- A verified cash-flow certificate. -/
structure VerifiedCashFlow where
  /-- Number of periods. -/
  n : ℕ
  /-- Cash flows. -/
  cf : Fin n → ℚ
  /-- The discount rate, if given (its NPV is `npv rate cf`, exact). -/
  rate : Option ℚ
  /-- The IRR bracket, if given. -/
  bracket : Option (ℚ × ℚ)
  /-- **Proof** of the bracket conditions. -/
  bracket_spec : ∀ lo hi, bracket = some (lo, hi) →
    -1 < lo ∧ lo < hi ∧ 0 < npv lo cf ∧ npv hi cf < 0
  /-- Whether the cash flows are conventional. -/
  conventional : Bool
  /-- **Proof** when `conventional = true`. -/
  conventional_spec : conventional = true → Conventional cf

/-- The cash flows over `ℝ`. -/
def VerifiedCashFlow.real (V : VerifiedCashFlow) : Fin V.n → ℝ := fun t => (V.cf t : ℝ)

/-- **An IRR lies in the certified bracket.** -/
theorem VerifiedCashFlow.irr_exists (V : VerifiedCashFlow) {lo hi : ℚ}
    (h : V.bracket = some (lo, hi)) :
    ∃ r ∈ Set.Ioo (lo : ℝ) hi, npv r V.real = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := V.bracket_spec lo hi h
  refine exists_irr V.real (by exact_mod_cast h1) (by exact_mod_cast h2) ?_ ?_
  · change 0 < npv (lo : ℝ) (fun t => (V.cf t : ℝ))
    rw [npv_cast]; exact_mod_cast h3
  · change npv (hi : ℝ) (fun t => (V.cf t : ℝ)) < 0
    rw [npv_cast]; exact_mod_cast h4

theorem VerifiedCashFlow.conventional_real (V : VerifiedCashFlow) (h : V.conventional = true) :
    Conventional V.real := by
  obtain ⟨⟨h0, hc0⟩, hnn, t, ht, hpos⟩ := V.conventional_spec h
  refine ⟨⟨h0, ?_⟩, fun s hs => ?_, t, ht, ?_⟩
  · change ((V.cf ⟨0, h0⟩ : ℚ) : ℝ) < 0
    exact_mod_cast hc0
  · change (0 : ℝ) ≤ ((V.cf s : ℚ) : ℝ)
    exact_mod_cast hnn s hs
  · change (0 : ℝ) < ((V.cf t : ℚ) : ℝ)
    exact_mod_cast hpos

/-- **The IRR is unique** for conventional cash flows. -/
theorem VerifiedCashFlow.irr_unique (V : VerifiedCashFlow) (h : V.conventional = true)
    {r₁ r₂ : ℝ} (h₁ : -1 < r₁) (h₂ : -1 < r₂) (e₁ : npv r₁ V.real = 0)
    (e₂ : npv r₂ V.real = 0) : r₁ = r₂ :=
  (V.conventional_real h).irr_unique h₁ h₂ e₁ e₂

/-- **Decision rule**: for conventional cash flows with a certified bracket
`[lo, hi]`, every discount rate in `(−1, lo]` gives a positive NPV. -/
theorem VerifiedCashFlow.npv_pos_of_le_lo (V : VerifiedCashFlow) (hc : V.conventional = true)
    {lo hi : ℚ} (h : V.bracket = some (lo, hi)) {r : ℝ} (hr : -1 < r) (hrl : r ≤ lo) :
    0 < npv r V.real := by
  obtain ⟨irr, ⟨hlo, -⟩, e⟩ := V.irr_exists h
  have h1 : (-1 : ℝ) < lo := by exact_mod_cast (V.bracket_spec lo hi h).1
  exact ((V.conventional_real hc).npv_pos_iff hr (by linarith) e).2 (lt_of_le_of_lt hrl hlo)

section Parse

/-- Validate a raw cash-flow certificate. -/
def verifyCashFlow (c : CashFlowLit) : Except String VerifiedCashFlow := do
  unless c.kind = "cash-flow" do throw s!"kind: expected \"cash-flow\", got \"{c.kind}\""
  let n := c.cashflows.size
  if n = 0 then throw "cashflows: at least one cash flow is needed"
  checkVector "cashflows" c.cashflows n
  let cf : Fin n → ℚ := fun t => vecEntry c.cashflows t
  let rate ← match c.discountRate with
    | none => pure none
    | some r => do
      if r.den = 0 then throw "discountRate: zero denominator"
      unless decide (-1 < r.toRat) do throw "discountRate must be > -1"
      pure (some r.toRat)
  let conv := decide (Conventional cf)
  have hconv : conv = true → Conventional cf := fun h => of_decide_eq_true h
  match c.irrBracket with
  | none => pure ⟨n, cf, rate, none, fun _ _ h => by simp at h, conv, hconv⟩
  | some b =>
    checkVector "irrBracket" b 2
    let lo := vecEntry b 0
    let hi := vecEntry b 1
    unless decide (-1 < lo ∧ lo < hi) do throw "irrBracket: need -1 < lo < hi"
    unless decide (0 < npv lo cf) do throw s!"irrBracket: NPV(lo) = {npv lo cf} is not > 0"
    unless decide (npv hi cf < 0) do throw s!"irrBracket: NPV(hi) = {npv hi cf} is not < 0"
    if h : -1 < lo ∧ lo < hi ∧ 0 < npv lo cf ∧ npv hi cf < 0 then
      pure ⟨n, cf, rate, some (lo, hi), fun lo' hi' e => by
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact h, conv, hconv⟩
    else throw "certificate invalid (bracket)"

/-- Parse a JSON string and `verifyCashFlow` it. -/
def verifyCashFlowJson (s : String) : Except String VerifiedCashFlow := do
  let j ← Json.parse s
  let c ← fromJson? (α := CashFlowLit) j
  verifyCashFlow c

end Parse

end EngFacts.Cert
