# Changelog

All notable changes to EngFacts are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) (pre-1.0: minor versions may break).

## [Unreleased]

### Added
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
