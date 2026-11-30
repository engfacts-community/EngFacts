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

## Next
- **Graph**: completeness of `connectedFromB` (`Connected → checker = true`),
  making it a decision procedure (`Decidable g.Connected`).
- **Civil**:
  - necessity of Maxwell's count (rank of the equilibrium matrix);
  - equilibrium matrix `A q = P + r` as a `Matrix` and its link to `internal`;
  - member forces from force densities given lengths (over `ℝ`, `√`);
  - stress / buckling checks via `Core.Bounds` and `Core.Units`;
  - frames (rotational DOFs, moments at nodes), 3D moment balance.
- **Control**:
  - stability certificates: check `P ≻ 0` and `P - AᵀPA ≻ 0` exactly over
    `ℚ` (LDLᵀ / Sylvester criterion) and conclude Lyapunov stability;
  - output feedback with `D ≠ 0` under `WellPosed`;
  - general feedback interconnection of two systems;
  - controllability / observability matrices and the rank tests;
  - continuous-time: matrix exponential solution, Lyapunov in continuous time.
- **Cert**:
  - code generator: `cert.json → Generated/Design.lean` with a
    `decide +kernel` theorem, for kernel-level checking in CI;
  - certificates for control (Lyapunov matrices, invariant polytopes);
  - floating-point certificates converted to exact rationals with explicit
    error budgets.
- **Units**: connect `Quantity` to Civil (typed loads and coordinates).
- **Tooling**: migrate to the Lean module system (`module`, `public import`,
  `@[expose]`), CI (GitHub Actions with `lake exe cache get`), doc-gen4.
- **SciLean**: add `EngFacts.Bridge.SciLean` once a SciLean release targets
  the same Lean toolchain as Mathlib. Requires system BLAS
  (`libopenblas-dev`).
