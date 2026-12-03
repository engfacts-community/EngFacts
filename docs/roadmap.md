# Roadmap

## v0.1 (done)
- Core: dimensions/quantities, positivity refinements, finite graphs with a
  sound connectivity checker.
- Control: LTI state space (discrete + continuous predicate), superposition,
  invariant sets, Lyapunov / ranking-function lemmas, quadratic Lyapunov
  test, series / parallel / output-feedback realisations with correctness
  proofs.
- Civil: non-degenerate meshes, supports, force-density nodal equilibrium,
  global force and moment balance.
- Cert: JSON truss certificates, proof-carrying `VerifiedTruss`, CLI.

## v0.2 (released 2026-12-01)
- Civil: equilibrium matrix `A` and statics matrix `[A | E]`, principle of
  virtual work (external work = internal work), **Maxwell's rule proved
  necessary** (`maxwellCount_of_loadCarrying`) and mechanism detection from a
  failed count (`exists_unbalanced_load`). Module `Civil.Truss.Statics`.
- Civil: **stability and determinacy certificates** (`Civil.Truss.Determinacy`,
  `Cert.Civil.Truss.Stability`): a right inverse of `[A | E]` proves the truss carries
  every load, a two-sided inverse proves static determinacy (and
  `m + r = d n`), a mechanism mode proves some load cannot be carried. JSON
  kind `truss-stability`, Python producer, corpus, CLI verdicts.
- Civil: **completeness** (Fredholm alternative): over a field exactly one of
  the two certificates exists; determinate ⇔ carries every load ∧
  `m + r = d n`. Checker about 3× faster (cached `S`, one product).
- Control: **exact Lyapunov certificates** for `x[k+1] = A x[k]`
  (`Core.Dynamics.Lyapunov.Discrete`, `Cert.Core.Dynamics.Lyapunov`, kind `dlti-lyapunov`): exponential
  decay, transient bounds, convergence to 0; Python producer and corpus.
- Tooling: GitHub Actions (build, tests, axiom audit of every declaration,
  all language examples, notebook, paper; weekly benchmarks).
- Civil: **sparse** stability checking (`mul_eq_sum_support`): a 162-DOF
  truss is checked in 2.1 s instead of 14.1 s (GitHub-hosted runner).
- Examples: stability and Lyapunov certificate producers in **C++, Java and
  Rust** (content-identical to the Python producer).
- Energy: **water distribution networks** (`Core.FlowNetwork`,
  `Civil.Hydraulic.PipeNetwork`, kind `pipe-network`): exact continuity,
  energy within an explicit tolerance, mass and power balance (Tellegen).
- Control: **continuous-time Lyapunov certificates** (`Core.Dynamics.Lyapunov.Continuous`,
  kind `ctlti-lyapunov`): checked over `ℚ`, transported to `ℝ`; exponential
  decay `V(x(t)) ≤ e^{−2αt} V(x(0))`, transient bounds and convergence for
  every real solution of `ẋ = A x`; Python producer, corpus, schema.
- Organisation: library reorganised by discipline (`Civil/Truss`,
  `Cert/Truss`, `Cert/Control`, `Control/Lyapunov`), Mathlib-style module
  docstrings, generated import file, `docs/organization.md`.
- Civil: **assembly-sequence certificates** (`Civil.Truss.Assembly`), a first
  step towards Laman's theorem: Henneberg type-I constructions from the
  ground or relative to the rigid motions prove the absence of mechanisms
  with certificates linear in the truss size (method of joints in reverse).

## v0.3 (released 2026-12-01)
- Layout until 0.5.0: `Core` plus one folder per OECD FORD field (`Civil` 2.1,
  `Electrical` 2.2, `Mechanical` 2.3, `Economics` 5.2), layering checked in
  CI (`scripts/check_layers.py`); see [organization.md](organization.md).
- Civil: **member strength and Euler buckling checks** (done:
  `Civil.Truss.Strength`, kind `truss-design`); next: inelastic buckling
  curves and design-code partial factors as explicit, documented options.
- Energy: DC power flow on `Core.FlowNetwork` (done: `Electrical.Power.DCPowerFlow`,
  kind `dc-power-flow`), N−1 security for line and generator outages with
  redispatch (done); next: AC power flow.
- Mechanics: rigid-body statics with tolerances (done:
  `Mechanical.Statics.Wrench`, kind `static-equilibrium`) and two-sided period
  bounds (done).
- Economics: NPV/IRR certificates (done: `Finance.DiscountedCashFlow`,
  kind `cash-flow`).
- Packaging: `englib-cert` Python package and a reusable GitHub Action
  (done).
- Mechanics: first module (done: `Mechanical.Vibration.Linear`, energy
  balance and natural-frequency certificates, kind `vibration-frequency`);
  forced harmonic response with amplitude bounds (done:
  `Mechanical.Vibration.Forced`, kind `forced-vibration`) and decay rates of
  free vibrations (done: `Mechanical.Vibration.Decay`, kind `vibration-decay`);
  next: strength of materials (beams).
- Community starter issues: continuous-time Lyapunov producers in C++/Java/
  Rust, LMI notebook,
  minimum service pressure in pipe networks, bibliography verification.

## Priorities from the state-of-the-art survey

See [state-of-the-art.md](state-of-the-art.md) §9. In short:

1. **Civil (unoccupied territory, highest novelty):** equilibrium matrix and
   rank, Maxwell's rule proved necessary, Laman's theorem (Henneberg moves),
   static-determinacy certificates, LP-based limit analysis (building on Lean
   LP duality).
2. **Control:** exact Lyapunov/LMI certificate checker over ℚ (LDLᵀ), reusing
   ideas from `leanprover/sos`; align definitions with Doll & Shames'
   control library rather than duplicating general stability theory.
3. **Units:** `Core.Units` now uses Physlib dimensions (done); work towards a shared Lean units library
   with Bobbin et al., `lean-units` and Physlib.
4. **Certificates:** follow the VIPR recipe (versioned format, corpus,
   reference + verified checker); cascaded continued-fraction rationalisation
   (as in vorc) in the Python helper.

## v0.4 (in progress)
- Every engineering group has a first module (done); next: the empty fields of
  [classification.md](classification.md), and JSON
  certificate kinds for the new fields where a producer would emit data
  (stoichiometry, treatment trains, chemostat design), and deeper content
  in 2.4 (reactor balances) and 2.7 (mass balances of water bodies).

## Next
- **Compliance** (`Core.Compliance`, done: foundation; first Eurocode clauses in
  `Civil.Steel.EN1993Compression`, not yet independently reviewed): more clauses,
  national annexes from their official texts, the 2022 edition;
  certificates that name the rule and list the evidence they rely on.
- **Explicit laws**: design checks name their law and version (done); next: the
  head-loss law of pipe networks (today fixed to `r Q |Q|`), the N−1 criterion,
  and more member laws (a design code only with its edition and clause).
- **Graph** (done): the connectivity checker is complete, so `Connected` is
  decidable.
- **Civil**:
  - Laman's theorem in 2D: Henneberg type-II moves, then the generic
    characterisation (type-I sequences are done, `Civil.Truss.Assembly`);
  - member forces from force densities given lengths (over `ℝ`, `√`);
  - stress / buckling checks via `Core.Bounds` and `Core.Units`;
  - beams and plane frames (done: `Civil.Beam`, `Civil.Frame`); next: proof of the static
    theorem, other loads and supports, elastic state of frames, space frames, 3D moment balance.
- **Control**:
  - tighter ultimate bounds per component (`xᵢ² ≤ (P⁻¹)ᵢᵢ V(x)`), and
    delays longer than one sample or with jitter (one-sample delay and
    bounded disturbances are done);
  - Lyapunov certificates for performance (bounded-real lemma, `H∞`
    bounds), invariant ellipsoids with input bounds (continuous- and
    discrete-time stability certificates are done);
  - notebook section rationalising a floating-point LMI solution;
  - output feedback with `D ≠ 0` under `WellPosed`;
  - general feedback interconnection of two systems;
  - controllability / observability matrices and the rank tests;
  - continuous-time: matrix exponential solution (existence of solutions of
    `ẋ = A x`; the Lyapunov theorems already hold for any solution);
  - C++/Fortran/Java/Rust producers for `ctlti-lyapunov`;
- **Cert**:
  - code generator: `cert.json → Generated/Design.lean` with a
    `decide +kernel` theorem, for kernel-level checking in CI;
  - certificates for control (Lyapunov matrices, invariant polytopes);
  - floating-point certificates converted to exact rationals with explicit
    error budgets.
- **Units**: connect `Quantity` to Civil (typed loads and coordinates).
- **Tooling**: migrate to the Lean module system (`module`, `public import`,
  `@[expose]`), CI (GitHub Actions with `lake exe cache get`), doc-gen4.
- **SciLean**: add `Englib.Bridge.SciLean` once a SciLean release targets
  the same Lean toolchain as Mathlib. Requires system BLAS
  (`libopenblas-dev`).
