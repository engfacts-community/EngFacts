# EngFacts

[![CI](https://github.com/ldallolio/EngFacts/actions/workflows/ci.yml/badge.svg)](https://github.com/ldallolio/EngFacts/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

**Machine-checked engineering facts and certificate checkers in Lean 4.**

EngFacts formalizes engineering models (control systems and structural
engineering, to start with) as dependent types with proved theorems, and
turns them into **proof-carrying checkers** for results computed by ordinary
programs in any language.

```text
 your solver (Python / C++ / Java / Rust / …)  ──►  certificate.json  ──►  engfacts-check (Lean)
        untrusted, fast, floating point ok          exact rationals          VERIFIED + proof, or a precise error
```

> ⚠️ **Engineering can bite.** A verified certificate means the *stated
> mathematical model* is consistent. It does **not** mean a real structure or
> controller is safe. EngFacts is not a substitute for a qualified engineer,
> design codes or independent checks. Read [DISCLAIMER.md](DISCLAIMER.md).

## Why

Engineering software is mostly imperative, numerical and unverified. Rather
than rewrite it, EngFacts **checks its answers**: a solver emits a small
certificate, and a formally verified checker either accepts it, producing
a value that *contains a proof* of the claimed property, or explains what is
wrong. All library theorems then apply to the accepted result.

* Invariants live in types: `Fin n` indices, edges carrying `u ≠ v`, meshes
  without zero-length elements, non-empty attached supports, matching signal
  dimensions in block diagrams, physical dimensions (`Quantity d α`).
* Proofs are `Prop`s, erased at runtime: zero overhead.
* Exact first: models are polynomial in the data and hold over any ring, so
  rational certificates are checked exactly.
* **No `sorry`, no `native_decide`**. Every theorem depends only on Lean's
  standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Quick start

```bash
# 1. Lean toolchain manager
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
# 2. Build (download prebuilt Mathlib first; never build Mathlib from source)
lake exe cache get
lake build
lake test
# 3. Check certificates
scripts/engfacts-check examples/certificates/*.json
# 4. All language examples
examples/run_all.sh
```

Then follow the **[tutorial](docs/tutorial.md)**.

## What is in EngFacts

The library is organised by engineering discipline, like Mathlib by field
(see [docs/organization.md](docs/organization.md); Mechanics and Energy are
planned).


| Module | Contents | Key proved results |
|---|---|---|
| `Core.Units` (Lean core only) | `Dim`, `Quantity d α`, `hooke`, units | dimension identities (`stiffness * length = force`, …) |
| `Core.Bounds` | `Pos`, `NonNeg`, `InRange`, `PosUnit` | closure of positivity, unit conversion round trip |
| `Core.Graph` (Lean core only) | `Edge n`, `FinGraph n`, reachability | soundness of the connectivity checker |
| `Control.StateSpace` | `StateSpace R σ ι ο`, `DLTI R n m p`, `ContLTI` | superposition, free/forced split, `x_k = Aᵏ x₀`, CT equilibria |
| `Control.Stability` | invariant sets, Lyapunov functions | sublevel invariance, ranking-function reachability, quadratic test `AᵀPA ≼ P` |
| `Control.Feedback` | series, parallel, output feedback | realisations agree with block-diagram semantics |
| `Control.Lyapunov.Basic` | exact positive-semidefiniteness certificates (`LDLᵀ`) | transfer from `ℚ` to `ℝ` |
| `Control.Lyapunov.Discrete` | exact Lyapunov certificates (`P`, `ε`, `ρ`, two `LDLᵀ` factorisations) | **exponential decay** `V(x_k) ≤ ρᵏ V(x₀)`, transient bound per state, **convergence to 0** |
| `Civil.Truss.Mesh` | `Mesh n d R` | positive element length |
| `Civil.Truss.Boundary` | `Support`, `Boundary`, Maxwell count | at least one restraint |
| `Civil.Truss.Equilibrium` | force-density nodal equilibrium | **global force balance**, **2D moment balance**, checker soundness |
| `Civil.Truss.Statics` | equilibrium matrix `A`, statics matrix `[A ∣ E]` | **virtual work**, **Maxwell's rule proved necessary**, mechanism detection |
| `Civil.Truss.Determinacy` | stability, determinacy, mechanisms | right inverse ⇒ carries every load; mechanism ⇒ some load cannot be carried; over a field **exactly one exists** (Fredholm alternative); determinate ⇔ carries every load ∧ `m + r = d n` |
| `Civil.Truss.Assembly` | assembly sequences (Henneberg type I, from the ground or relative to the rigid motions) | a valid sequence leaves **no mechanism**, hence carries every load; certificates linear in the truss size |
| `Cert.Basic` | shared JSON helpers (exact rationals, shape checks, untrusted small inverses) | — |
| `Cert.Truss.Equilibrium` | JSON equilibrium certificates, `VerifiedTruss` | soundness by construction |
| `Cert.Truss.Stability` | JSON stability / mechanism / assembly certificates | soundness by construction |
| `Control.Lyapunov.Continuous` | exact Lyapunov certificates for `ẋ = A x` (`P`, `ε`, `α`, two `LDLᵀ` factorisations) | **exponential decay** `V(x(t)) ≤ e^{−2αt} V(x(0))` for every real solution, transient bound per state, **convergence to 0** |
| `Cert.Control.Lyapunov` | JSON Lyapunov certificates (discrete and continuous time) | soundness by construction |

144 theorems in about 3,700 lines of Lean (`scripts/module_stats.py`). CI audits the axioms of all ~1,170
declarations (`scripts/CheckAxioms.lean`).

## Certificates from other languages

| Language | Example | Notes |
|---|---|---|
| Python | [`examples/python`](examples/python) | stdlib only; reusable `engfacts_cert.py` |
| Jupyter | [`EngFacts_truss_certificates.ipynb`](examples/python/EngFacts_truss_certificates.ipynb) | certifies a **floating-point** numpy solve |
| C++ | [`examples/cpp`](examples/cpp) | C++17, overflow-checked rationals; all three certificate kinds |
| Java | [`examples/java`](examples/java) | single file, Java 17+, `BigInteger`; all three kinds |
| Rust | [`examples/rust`](examples/rust) | no dependencies, checked `i128`; all three kinds |

Three certificate kinds:

| `kind` | Claim | Example producer |
|---|---|---|
| `truss-equilibrium` | a claimed state is in static equilibrium | all languages |
| `truss-stability` | the truss carries every load (right inverse of `[A ∣ E]`, or an assembly sequence) or is a mechanism | [`truss_stability.py`](examples/python/truss_stability.py) |
| `dlti-lyapunov` | `x[k+1] = A x[k]` is exponentially stable with rate `ρ` | [`lyapunov.py`](examples/python/lyapunov.py) |
| `ctlti-lyapunov` | `ẋ = A x` is exponentially stable with decay rate `α` | [`lyapunov_continuous.py`](examples/python/lyapunov_continuous.py) |

Interface: write JSON ([format](docs/certificate-format.md), JSON Schemas for
[equilibrium](schemas/truss-certificate.schema.json),
[stability](schemas/truss-stability.schema.json) and
[Lyapunov](schemas/dlti-lyapunov.schema.json),
[continuous-time Lyapunov](schemas/ctlti-lyapunov.schema.json)), run
`scripts/engfacts-check [--json] FILE...`, read the exit status
(`0` verified, `1` rejected, `2` error).

## Using EngFacts in your Lean project

The Lake package is `engfacts`; the library and namespace are `EngFacts`.
In your `lakefile.toml`:

```toml
[[require]]
name = "engfacts"
git = "https://github.com/ldallolio/EngFacts"
rev = "main"   # or a release tag
```

Then `import EngFacts` (or a single module, e.g. `import EngFacts.Civil.Truss.Assembly`).
Your project must use the same Lean and Mathlib versions (below).

## Pinned versions

| Component | Version |
|---|---|
| Lean | `v4.36.0` (`lean-toolchain`) |
| Mathlib | `v4.36.0` (exact commit in `lake-manifest.json`) |
| SciLean | not yet (see below) |

**SciLean.** Its `master` currently targets Lean `v4.28.0-rc1` and needs a
system BLAS (`libopenblas-dev`). Lean packages must share one toolchain, so
it cannot be combined with Mathlib `v4.36.0` today. The control modules use
Mathlib's `Matrix`; a bridge is planned ([roadmap](docs/roadmap.md)).

**Module system.** Mathlib `v4.36` uses Lean's module system; EngFacts files
are not modules yet, so their definitions stay transparent to `decide`.
`allowNonModules = true` silences the corresponding Lake warning.

**Why no native executable.** `engfacts-check` runs `CheckCert.lean` in the
Lean interpreter against prebuilt `.olean` files. A native binary would
require compiling every imported Mathlib module to object code: hours of CPU
for no benefit to checking.

## Trust model (short version)

* **Kernel-checked**: all theorems, and `decide +kernel` claims on fixed data
  (see `Tests/Smoke.lean` and the tutorial). CI checks that every EngFacts
  declaration depends only on the three standard axioms.
* **Proof-carrying**: `Cert.verify` returns a `VerifiedTruss` that contains a
  proof of validity. Trusted additionally: the JSON-to-object mapping in
  `EngFacts/Cert/Truss/Equilibrium.lean` and the Lean runtime.
* **Never trusted**: the solvers that produce certificates.

Details: [docs/architecture.md](docs/architecture.md), [DISCLAIMER.md](DISCLAIMER.md).

## Documentation

* [Tutorial](docs/tutorial.md): first certificate, first theorem
* [Certificate format](docs/certificate-format.md)
* [Architecture](docs/architecture.md) · [Roadmap](docs/roadmap.md)
* [State of the art and related projects](docs/state-of-the-art.md)
* [Examples](examples/README.md)
* Paper: [`docs/paper/engfacts.tex`](docs/paper/engfacts.tex) (build:
  `cd docs/paper && latexmk -lualatex engfacts.tex`)

## Community

EngFacts wants engineers and formalizers working together. Engineers: bring
models, assumptions and real workflows, no Lean needed to start. Formalizers:
bring proofs and infrastructure. See [CONTRIBUTING.md](CONTRIBUTING.md) and
the [Code of Conduct](CODE_OF_CONDUCT.md). Found a statement that could
mislead? Open a **`soundness`** issue: highest priority.

## How to cite

EngFacts is free software and **citeware**: if it helps your research,
teaching or engineering work, please cite it.

```bibtex
@misc{dallolio2026engfacts,
  author       = {Luca Dall'Olio},
  title        = {{EngFacts}: Machine-Checked Engineering Facts and Certificate Checking in {Lean}~4},
  year         = {2026},
  howpublished = {\url{https://github.com/ldallolio/EngFacts}},
  note         = {Version 0.1.0}
}
```

GitHub shows a "Cite this repository" button generated from
[CITATION.cff](CITATION.cff).

## License

[Apache License 2.0](LICENSE), the same as Mathlib and SciLean. It is
permissive like MIT, and adds an explicit patent grant and explicit
disclaimers of warranty and liability (sections 7–8). See also
[NOTICE](NOTICE).

EngFacts was created by Luca Dall'Olio and is maintained by
**Alter Ego Engineering** together with the community. The existing code is
copyright Alter Ego Engineering; contributors keep the copyright of their
contributions, which they license under the same Apache-2.0 terms. There is
no contributor licence agreement.
