/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Monotone.Defs

/-!
# Redundancy and single failure

## Main definitions

* `Redundancy.Tolerates`: the function works after any `f` failures.
* `Redundancy.atLeast`: a function that needs `k` working components.
* `Redundancy.SupportOK`: no support (power, cooling) is shared by all.

## Main statements

* `Redundancy.tolerates_atLeast_iff`: `k` out of `n` tolerates `f` failures
  exactly when `k + f ≤ n`.
* `Redundancy.Tolerates.mono`: tolerating more failures includes fewer.
* `Redundancy.Tolerates.support`: losing one support is survived if no support feeds more
  than `f` components.

## Implementation notes

Failures only remove components, and success depends only on those left.
Common-cause failures are covered only through declared supports.

## Tags

redundancy, single failure criterion, reliability, common cause
-/

namespace EngFacts

namespace Redundancy

variable {C : Type} [Fintype C] [DecidableEq C]

/-- The function works whatever `f` or fewer components have failed. -/
def Tolerates (works : Finset C → Prop) (f : ℕ) : Prop :=
  ∀ failed : Finset C, failed.card ≤ f → works (Finset.univ \ failed)

/-- **Single failure criterion.** -/
abbrev SingleFailure (works : Finset C → Prop) : Prop := Tolerates works 1

/-- Needs at least `k` working components. -/
def atLeast (k : ℕ) (working : Finset C) : Prop := k ≤ working.card

/-- Tolerating `f` failures includes fewer. -/
theorem Tolerates.mono {works : Finset C → Prop} {f g : ℕ} (h : Tolerates works f) (hg : g ≤ f) :
    Tolerates works g := fun s hs => h s (hs.trans hg)

/-- **`k` out of `n` tolerates `f` failures exactly when `k + f ≤ n`**, for `f ≤ n`. -/
theorem tolerates_atLeast_iff {k f : ℕ} (hf : f ≤ Fintype.card C) :
    Tolerates (C := C) (atLeast k) f ↔ k + f ≤ Fintype.card C := by
  constructor
  · intro h
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C))
      (by simpa using hf)
    have h1 := h s hs.le
    rw [atLeast, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs] at h1
    omega
  · intro h s hs
    rw [atLeast, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
    omega

/-- Each support feeds at most `f` components. -/
def SupportOK {S : Type} (feeds : S → Finset C) (f : ℕ) : Prop := ∀ s, (feeds s).card ≤ f

/-- **Losing one support is survived.** -/
theorem Tolerates.support {S : Type} {works : Finset C → Prop} {feeds : S → Finset C} {f : ℕ}
    (h : Tolerates works f) (hs : SupportOK feeds f) (s : S) :
    works (Finset.univ \ feeds s) := h _ (hs s)

end Redundancy

end EngFacts
