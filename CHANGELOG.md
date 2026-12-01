# Changelog

All notable changes to EngFacts are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) (pre-1.0: minor versions may break).

## [Unreleased]

### Added
- Lake package renamed `engfacts` (library and namespace stay `EngFacts`);
  repository moved to https://github.com/ldallolio/EngFacts; README shows how
  to depend on it. Affiliation (Alter Ego Engineering) in `CITATION.cff` and
  the paper.
- Mathlib-style file headers; Mathlib's style linters enabled for the
  library; `scripts/Lint.lean` (Batteries environment linters); CI fails on
  any lint warning.
- `Civil.Statics`: equilibrium matrix and statics matrix `[A | E]`, link to
  nodal equilibrium, principle of virtual work, Maxwell's rule proved
  necessary over any field, mechanism detection when the count fails.
- `Civil.Determinacy`: stability (right inverse of `[A | E]`), static
  determinacy (two-sided inverse; then `m + r = d n` over a field), and
  mechanism certificates via virtual work; the two are mutually exclusive.
- `Cert.Stability`: `truss-stability` JSON certificates with proof-carrying
  `VerifiedStable` / `VerifiedMechanism`; `engfacts-check` dispatches on
  `kind` and reports `determinate`, `stable` or `mechanism`; unknown kinds
  are rejected. Schema `schemas/truss-stability.schema.json`.
- Python: `stability_certificate` (exact rank analysis) and
  `examples/python/truss_stability.py`; seven new corpus certificates.
- Completeness of stability certificates over a field (Fredholm
  alternative, `loadCarrying_iff_no_mechanism`, `exists_rightInverse_iff`)
  and `determinate_iff` (carries every load ∧ `m + r = d n`); faster
  stability checking (cached statics matrix, single product, reindexing
  lemma `loadCarrying_of_submatrix`).
- `Control.Lyapunov` / `Cert.Lyapunov`: exact Lyapunov certificates for
  `x[k+1] = A x[k]` (`dlti-lyapunov` JSON), with exponential decay,
  per-component transient bounds and convergence to 0; Python producer
  `examples/python/lyapunov.py`, six corpus files, schema
  `schemas/dlti-lyapunov.schema.json`; kernel-checked example in the tests.
- Sparse stability checking (`Cert.mul_eq_sum_support`): the product
  `S · G` only visits the nonzero columns of each row of `S`, after checking
  that all other entries vanish.
- C++, Java and Rust examples now also produce `truss-stability` and
  `dlti-lyapunov` certificates (content-identical to the Python producer).
- Docs: the Java example needs Java 17+ (records), not 11.
- `Civil.Assembly`: assembly sequences (Henneberg type I). From the
  ground (each node held by supports and members to earlier nodes) or
  relative to a rigid base (`Mesh.RigidBase`: the free truss is assembled
  relative to `d(d+1)/2` base directions, and the supports must stop every
  rigid motion). A valid sequence proves that no mechanism exists
  (`Boundary.eq_zero_of_assembly`, `Boundary.eq_zero_of_rigidBase`), hence
  load-carrying, and determinacy when `m + r = d n`.
- `truss-stability` certificates accept `assembly` (and optional `base`)
  instead of `rightInverse`: `d` small integers per node instead of
  `(m + r) · d n` rationals; the checker computes and checks the small
  inverses itself. Python `assembly_certificate` (greedy search), six new
  corpus files including a 3D tetrahedron; schema updated.
- `scripts/CheckAxioms.lean`: audits the axioms of every EngFacts
  declaration; `scripts/benchmark.py`: checking-time scaling.
- GitHub Actions: Lean build/tests/axiom audit, language examples, notebook,
  paper (artifact); weekly benchmarks. README badges.
- Smoke tests: matrix form of the triangle solution, a four-bar square
  proved to be a mechanism, a kernel-checked sway mechanism of a square that
  passes Maxwell's count, JSON stability checks.
- `docs/state-of-the-art.md`: bibliography and related-projects survey.

## [0.1.0] - unreleased

### Added
- `Core`: type-level dimensions (`Dim`, `Quantity`), positivity refinements,
  finite graphs with a sound connectivity checker.
- `Control`: LTI state-space systems, superposition and free/forced
  decomposition, invariant sets, Lyapunov and ranking-function lemmas,
  quadratic Lyapunov test, series/parallel/output-feedback realisations.
- `Civil`: non-degenerate meshes, supports and boundary conditions,
  force-density equilibrium with global force and 2D moment balance.
- `Cert`: JSON truss certificate format, proof-carrying `VerifiedTruss`,
  `scripts/engfacts-check` CLI with `--json` output.
- Examples in Python (incl. Jupyter notebook), C++, Java and Rust.
- Documentation, disclaimer, citation metadata and paper draft.
