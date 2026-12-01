/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import EngFacts.Core.Dynamics.StateSpace

/-!
# Interconnections: series, parallel and static output feedback

Signal dimensions are matched **at the type level**: in `series G₁ G₂` the
input index of `G₂` *is* the output index of `G₁`, so connecting a 3-output
block into a 2-input block does not typecheck.

## Main definitions

* `StateSpace.series`, `StateSpace.parallel`, `StateSpace.outputFeedback`:
  state-space realisations of the interconnections.
* `StateSpace.WellPosed`: the feedback loop has no algebraic loop.

## Main statements

* `series_step`, `series_output`, `parallel_step`, `parallel_output`,
  `outputFeedback_step`, `outputFeedback_output`: each realisation agrees
  with the block-diagram semantics.
* `wellPosed_of_D_eq_zero`: strictly proper plants give well-posed loops.

## Implementation notes

Output feedback is realised for `D = 0`; the general well-posed case is on
the roadmap.

## Tags

interconnection, series, parallel, feedback, block diagram
-/

open Matrix

namespace EngFacts

namespace StateSpace

variable {R : Type} [CommRing R]
variable {σ σ₁ σ₂ ι ο ο₁ ο₂ : Type} [Fintype σ] [Fintype σ₁] [Fintype σ₂] [Fintype ι]
  [Fintype ο₁]

/-- Series (cascade) connection `u → G₁ → G₂ → y`; the state is `σ₁ ⊕ σ₂`. -/
def series (G₁ : StateSpace R σ₁ ι ο₁) (G₂ : StateSpace R σ₂ ο₁ ο₂) :
    StateSpace R (σ₁ ⊕ σ₂) ι ο₂ where
  A := fromBlocks G₁.A 0 (G₂.B * G₁.C) G₂.A
  B := fromRows G₁.B (G₂.B * G₁.D)
  C := fromCols (G₂.D * G₁.C) G₂.C
  D := G₂.D * G₁.D

/-- The series realisation steps each subsystem, feeding `G₁`'s output to `G₂`. -/
theorem series_step (G₁ : StateSpace R σ₁ ι ο₁) (G₂ : StateSpace R σ₂ ο₁ ο₂)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (series G₁ G₂).step (Sum.elim x₁ x₂) u =
      Sum.elim (G₁.step x₁ u) (G₂.step x₂ (G₁.output x₁ u)) := by
  funext i
  cases i
  · simp [series, step, fromBlocks_mulVec, fromRows_mulVec]
  · simp [series, step, output, fromBlocks_mulVec, fromRows_mulVec, mulVec_add,
      mulVec_mulVec]
    abel

/-- The series output is `G₂`'s output driven by `G₁`'s output. -/
theorem series_output (G₁ : StateSpace R σ₁ ι ο₁) (G₂ : StateSpace R σ₂ ο₁ ο₂)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (series G₁ G₂).output (Sum.elim x₁ x₂) u = G₂.output x₂ (G₁.output x₁ u) := by
  simp [series, output, fromCols_mulVec, mulVec_add, mulVec_mulVec]
  abel

/-- Parallel connection: same input to both, outputs summed. -/
def parallel (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ι ο) :
    StateSpace R (σ₁ ⊕ σ₂) ι ο where
  A := fromBlocks G₁.A 0 0 G₂.A
  B := fromRows G₁.B G₂.B
  C := fromCols G₁.C G₂.C
  D := G₁.D + G₂.D

/-- The parallel realisation steps both subsystems independently. -/
theorem parallel_step (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ι ο)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (parallel G₁ G₂).step (Sum.elim x₁ x₂) u = Sum.elim (G₁.step x₁ u) (G₂.step x₂ u) := by
  funext i
  cases i <;> simp [parallel, step, fromBlocks_mulVec, fromRows_mulVec]

/-- The parallel output is the sum of the outputs. -/
theorem parallel_output (G₁ : StateSpace R σ₁ ι ο) (G₂ : StateSpace R σ₂ ι ο)
    (x₁ : σ₁ → R) (x₂ : σ₂ → R) (u : ι → R) :
    (parallel G₁ G₂).output (Sum.elim x₁ x₂) u = G₁.output x₁ u + G₂.output x₂ u := by
  simp [parallel, output, fromCols_mulVec, add_mulVec]
  abel

variable [Fintype ο]

/-- The output-feedback loop `u = K y + v` is well posed (no singular
algebraic loop) when `1 - D K` is invertible. Strictly proper plants
(`D = 0`) are always well posed (`wellPosed_of_D_eq_zero`). -/
def WellPosed [DecidableEq ο] (G : StateSpace R σ ι ο) (K : Matrix ι ο R) : Prop :=
  IsUnit (1 - G.D * K)

theorem wellPosed_of_D_eq_zero [DecidableEq ο] (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (hD : G.D = 0) : G.WellPosed K := by
  simp [WellPosed, hD]

/-- Static output feedback `u = K y + v` around a strictly proper plant
(the realisation below is correct when `G.D = 0`, see `outputFeedback_output`).
Closed-loop state matrix: `A + B K C`. -/
def outputFeedback (G : StateSpace R σ ι ο) (K : Matrix ι ο R) : StateSpace R σ ι ο where
  A := G.A + G.B * K * G.C
  B := G.B
  C := G.C
  D := 0

/-- The closed loop steps the plant with input `K (C x) + v`. -/
theorem outputFeedback_step (G : StateSpace R σ ι ο) (K : Matrix ι ο R)
    (x : σ → R) (v : ι → R) :
    (G.outputFeedback K).step x v = G.step x (K *ᵥ (G.C *ᵥ x) + v) := by
  simp [outputFeedback, step, add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- For a strictly proper plant, the closed-loop output equals the plant output
under the feedback input, i.e. the loop equation `u = K y + v` holds. -/
theorem outputFeedback_output (G : StateSpace R σ ι ο) (K : Matrix ι ο R) (hD : G.D = 0)
    (x : σ → R) (v : ι → R) :
    (G.outputFeedback K).output x v = G.output x (K *ᵥ G.output x 0 + v) := by
  simp [outputFeedback, output, hD]

end StateSpace

end EngFacts
