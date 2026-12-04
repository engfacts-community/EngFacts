/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Robust
import Englib.Core.Root

/-!
# Root certificates (JSON)

A `root` certificate claims that the equation `formula = 0` has a solution for the input number
`unknown` between the two ends of its range, for every value of the other inputs in their ranges.
It checks the answer of a solver for an equation with no closed form (a friction factor, a rate of
return, a balance temperature).

```json
{ "kind": "root", "formula": {}, "inputs": [{"name": "t", "lo": {}, "hi": {}}], "unknown": 0 }
```

The formula and the inputs are written as for `robust`. The checker proves, with exact fractions,
that the formula has one sign at the low end of the unknown and the opposite sign at the high end,
and that it is continuous in between.

## Main definitions

* `Cert.RootLit`, `Cert.VerifiedRoot`, `Cert.verifyRootJson`.

## Main statements

* `Cert.VerifiedRoot.exists_root`: **for every value of the other inputs in their ranges, the
  formula is 0 for some value of the unknown in its range**.

## Tags

certificate, JSON, root, nonlinear equation, intermediate value theorem
-/

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RootLit where
  /-- Must be `"root"`. -/
  kind : String
  /-- The formula (JSON tree, as for `robust`). -/
  formula : Json
  /-- Inputs and their ranges; the unknown's range is where the root lies. -/
  inputs : Array InputLit
  /-- Number of the unknown input. -/
  unknown : Nat
  deriving FromJson, ToJson

/-- If `x` lies in the box, so does `x` with input `k` changed to `t` in its range. -/
lemma inBox_update {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : Formula.InBox box x) {k : ℕ}
    (hk : k < box.size) {t : ℝ} (ht : Interval.Mem t (Formula.toR box[k])) :
    Formula.InBox box (Function.update x k t) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    simpa using ht
  · simpa [Function.update_of_ne hjk] using hx j hj

/-- A verified root certificate. -/
structure VerifiedRoot where
  /-- The formula. -/
  f : Formula
  /-- Ranges of the inputs. -/
  box : Array (Interval ℚ)
  /-- Number of the unknown. -/
  k : ℕ
  /-- The unknown is an input. -/
  hk : k < box.size
  /-- Range of the formula on the box. -/
  I : Interval ℚ
  /-- Range at the low end of the unknown. -/
  Ja : Interval ℚ
  /-- Range at the high end of the unknown. -/
  Jb : Interval ℚ
  /-- **Proof**: the range exists on the whole box (so the formula is continuous). -/
  hI : Formula.enclose box f = some I
  /-- **Proof**: range at the low end. -/
  ha : Formula.enclose (box.set k ⟨box[k].lo, box[k].lo⟩ hk) f = some Ja
  /-- **Proof**: range at the high end. -/
  hb : Formula.enclose (box.set k ⟨box[k].hi, box[k].hi⟩ hk) f = some Jb
  /-- **Proof**: opposite signs, and the ends in order. -/
  ok : box[k].lo ≤ box[k].hi ∧ ((Ja.hi ≤ 0 ∧ 0 ≤ Jb.lo) ∨ (0 ≤ Ja.lo ∧ Jb.hi ≤ 0))

/-- **For every value of the other inputs in their ranges, the formula is 0 for some value of the
unknown in its range.** -/
theorem VerifiedRoot.exists_root (V : VerifiedRoot) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    ∃ t ∈ Set.Icc ((V.box[V.k]'V.hk).lo : ℝ) (V.box[V.k]'V.hk).hi,
      V.f.eval (Function.update x V.k t) = 0 := by
  have hab : ((V.box[V.k]'V.hk).lo : ℝ) ≤ (V.box[V.k]'V.hk).hi := by exact_mod_cast V.ok.1
  have hin : ∀ t ∈ Set.Icc ((V.box[V.k]'V.hk).lo : ℝ) (V.box[V.k]'V.hk).hi,
      Formula.InBox V.box (Function.update x V.k t) := fun t ht => inBox_update hx V.hk ht
  have hend : ∀ c : ℚ, Formula.InBox V.box (Function.update x V.k c) →
      Formula.InBox (V.box.set V.k ⟨c, c⟩ V.hk) (Function.update x V.k c) := fun c hc =>
    Formula.inBox_set hc V.hk (by simp [Formula.toR, Interval.Mem])
  have hA := Formula.mem_enclose (hend _ (hin _ ⟨le_rfl, hab⟩)) V.f V.ha
  have hB := Formula.mem_enclose (hend _ (hin _ ⟨hab, le_rfl⟩)) V.f V.hb
  refine Formula.exists_root hab hin V.hI ?_
  have eA1 : (Formula.toR V.Ja).hi = (V.Ja.hi : ℝ) := rfl
  have eA2 : (Formula.toR V.Ja).lo = (V.Ja.lo : ℝ) := rfl
  have eB1 : (Formula.toR V.Jb).hi = (V.Jb.hi : ℝ) := rfl
  have eB2 : (Formula.toR V.Jb).lo = (V.Jb.lo : ℝ) := rfl
  rcases V.ok.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨hA.2.trans ?_, le_trans ?_ hB.1⟩
    · rw [eA1]; exact_mod_cast h1
    · rw [eB2]; exact_mod_cast h2
  · right
    refine ⟨le_trans ?_ hA.1, hB.2.trans ?_⟩
    · rw [eA2]; exact_mod_cast h1
    · rw [eB1]; exact_mod_cast h2

/-- Validate a raw `root` certificate. -/
def verifyRoot (c : RootLit) : Except String VerifiedRoot := do
  unless c.kind = "root" do throw s!"kind: expected \"root\", got \"{c.kind}\""
  let f ← parseFormula c.formula
  for inp in c.inputs, j in [0:c.inputs.size] do
    checkVector s!"inputs[{j}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"input {inp.name}: lo is above hi"
  let box : Array (Interval ℚ) := c.inputs.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  let k := c.unknown
  if hk : k < box.size then
    let lo := box[k].lo
    let hi := box[k].hi
    match hI : Formula.enclose box f with
    | none => throw s!"formula: no range on the whole box (a divisor range contains 0, a square {
        ""}root or a logarithm has a bad range, or an input is missing)"
    | some I =>
      match ha : Formula.enclose (box.set k ⟨lo, lo⟩ hk) f,
          hb : Formula.enclose (box.set k ⟨hi, hi⟩ hk) f with
      | some Ja, some Jb =>
        if h : lo ≤ hi ∧ ((Ja.hi ≤ 0 ∧ 0 ≤ Jb.lo) ∨ (0 ≤ Ja.lo ∧ Jb.hi ≤ 0)) then
          pure ⟨f, box, k, hk, I, Ja, Jb, hI, ha, hb, h⟩
        else
          throw s!"no sign change shown: at the low end the formula lies in [{showDec Ja.lo 6}, {
            showDecUp Ja.hi 6}], at the high end in [{showDec Jb.lo 6}, {showDecUp Jb.hi 6}]; {
            ""}each must stay on one side of 0, on opposite sides"
      | _, _ => throw "formula: no range at an end of the unknown"
  else
    throw s!"unknown: input {k} does not exist"

/-- Parse a JSON string and `verifyRoot` it. -/
def verifyRootJson (s : String) : Except String VerifiedRoot := do
  let j ← Json.parse s
  let c ← fromJson? (α := RootLit) j
  verifyRoot c

end Englib.Cert
