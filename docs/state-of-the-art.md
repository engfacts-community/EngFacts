# State of the art and related projects

*Survey date: 30 November 2026. Scope: formal verification relevant to
EngFacts. That means Lean and other proof assistants applied to physical units,
control systems, structural mechanics and numerics, plus checking external
solver results with certificates.*

**How to read this document.** Each entry is marked by how well it was checked:
**[read]** means the abstract or paper text was read; **[listing]** means only
search-result snippets, package listings or project pages were seen. Before
citing anything in a publication, check it against the primary source. Dates
come from the sources; several 2026 items are preprints that have not been
peer-reviewed.

---

## 1. Executive summary

| Area | What exists | EngFacts position |
|---|---|---|
| **Structural / civil engineering** | Practically nothing in modern proof assistants. One 1990 paper applies theorem proving to truss analysis (§5). FEM foundations are being formalized in Coq (Lax–Milgram, Lebesgue integration) and elliptic PDE theory in Lean 4. No formalization of truss equilibrium, supports or rigidity (Laman/Maxwell) was found. | **Clear gap: EngFacts is a first mover.** |
| **Control theory in Lean** | Two 2026 libraries: Doll & Shames (Lyapunov stability via filters, input–output stability, small-gain) and `lyapunov-odes-lean` (Lyapunov theorems for ODEs). The Rocq/Coq, HOL Light, Isabelle and KeYmaera X communities are more mature. | **Overlap on Lyapunov basics.** The niche is finite-dimensional **LTI state space**, block-diagram **interconnections** and **exact certificates**, which none of these cover. Collaborate rather than duplicate. |
| **Units / dimensions in Lean** | Bobbin et al. 2025 (dimension group, Buckingham Π), `lean-units` (SI/Imperial, `Float`), Physlib Zulip discussions; Isabelle's `Physical_Quantities` (Foster & Wolff). | **Crowded.** Our `Core.Units` is minimal by design. Align with, or bridge to, a community library instead of growing our own. |
| **Certificate checking in Lean** | LeanVIPR (verified MILP certificate checker), vorc (float → exact-rational certificates), `leanprover/sos` (SOS with `decide +kernel`), lean-smt (SMT proof reconstruction), LP duality theory. | **The approach is validated.** EngFacts' distinct contribution is *engineering-domain* certificates with a language-neutral CLI. |
| **Verified floating point / numerics** | Mature in Rocq (Flocq, VCFloat2, LAProof) and Isabelle (Immler's verified ODE solver). Early in Lean (Flean, FloatSpec). | Keep floats **outside** the trusted base for now, as EngFacts does. Revisit when FloatSpec matures. |

**Three things no existing project offers, and EngFacts can:**
1. Machine-checked **structural statics**: equilibrium, supports, global
   balance, and in future rigidity and determinacy.
2. Exact **Lyapunov/LMI certificate checking for LTI systems** in Lean 4. A
   rational `P ≻ 0` with `P − AᵀPA ≻ 0` checked exactly was not found anywhere
   (`leanprover/sos` and the "exact LDLᵀ" work, §6, are the closest building
   blocks).
3. A **cross-language certificate interface** aimed at engineering
   practitioners, with an explicit responsible-use framing.

---

## 2. Lean scientific ecosystem

| Project | What it is | Status / toolchain | Relevance |
|---|---|---|---|
| **Mathlib** | The general mathematics library | Lean `v4.36.0` (our pin) | Foundation for EngFacts |
| **SciLean** (T. Skřivan) [listing] | Scientific computing in Lean: autodiff, symbolic transformations, ODE solvers, BLAS-backed arrays | Apache-2.0, ~415 stars, self-described proof of concept; last push June 2025; needs OpenBLAS; pins Lean `v4.28.0-rc1` | Planned bridge for numerics. Toolchain mismatch blocks it today. |
| **Physlib** (formerly PhysLean / HepLean, J. Tooby-Smith et al.) [listing] | Physics results by subject (high energy physics, classical mechanics, space and time…), merged with Lean-QuantumInfo; now under `leanprover-community/physlib` | Pins Lean `v4.28.0` (per secondary summary); HepLean paper in *Computer Physics Communications* (2025), arXiv:2405.08863 | Closest "domain science in Lean" community. Engineering is out of its scope. Natural partner for units. |
| **EllipticPDE** (Soto Franco & Marshall-Stevens, arXiv:2609.32561) [read] | Lean 4 linear elliptic PDE theory: Poincaré, Lax–Milgram, Gårding, Fredholm alternative, Rellich–Kondrachov, interior H² regularity | Lean `v4.31.0-rc1`; no `sorry`; some lemmas in a Mathlib fork; no boundary regularity yet | Long-term foundation for **continuum mechanics / FEM** in Lean |
| **Tao's *Analysis* companion** [listing] | Includes a `UnitsSystem` example used in Zulip discussions on units | Educational | Design reference for units |

**Ecosystem fact to plan around:** each project pins its own Lean version:
Physlib and `lyapunov-odes-lean` `v4.28`, EllipticPDE `v4.31-rc1`,
`lean-units` `v4.24`, EngFacts `v4.36`. A Lean project can depend only on
packages built for the same toolchain, so **interoperability means agreeing on
versions or upstreaming to Mathlib**.

---

## 3. Physical units and dimensions

| Work | System | Approach | Notes |
|---|---|---|---|
| Bobbin, Jones, Velkey, Josephson, *Formalizing dimensional analysis using the Lean theorem prover*, arXiv:2509.13142 (Sep 2025) [read] | Lean 4 + Mathlib | Dimensions as maps from base dimensions to exponents, proved to form an abelian group; derived dimensions, homogeneity theorems, SI units and constants, **Buckingham Π theorem** | Most thorough formal treatment in Lean. ATOMSLab package `LeanDimensionalAnalysis` has failing builds on several Lean versions [listing]. |
| `lean-units` (ecyrbe) [read listing] | Lean 4 + Mathlib | `DFinsupp` dimensions with rational exponents; units with affine conversion; SI/ExtraSI/Imperial/Natural; tactics `auto_dim`, `auto_equiv` | MIT; values are **`Float`**; "formal-proof support still a work in progress"; Lean `v4.24`. Practical rather than foundational. |
| Physlib Zulip "physical units" thread (May 2025) [listing] | Lean | Discussion; links to the Tao `UnitsSystem` API idea | No settled module found |
| Foster & Wolff, *Automated Reasoning for Physical Quantities, Units, and Measurements in Isabelle/HOL*, ICECCS 2023, pp. 136–141; AFP `Physical_Quantities` [read abstract] | Isabelle/HOL | Quantity types indexed by dimension *types* inside HOL; ISQ and SI with 22 derived units; conversions to British Imperial units | Mature reference design |
| Kennedy, *Types for Units-of-Measure*, CEFP 2009 | F# (programming language) | Type inference for units | Classic PL reference |

**Implication.** EngFacts' `Dim` (integer exponents of L, M, T) is a small
special case of the Bobbin / `lean-units` designs, which use rational exponents
over arbitrary base dimensions. Recommendation: keep `Core.Units` Init-only and
tiny for v0.x, and open a discussion with those authors and Physlib about a shared,
Mathlib-quality units library that EngFacts can depend on later.

---

## 4. Control systems

### 4.1 In Lean 4

| Work | Content | Relation to EngFacts |
|---|---|---|
| Doll & Shames (University of Melbourne), *Foundations of Machine-Checked Control Theory in Lean*, arXiv:2607.19727 (Jul 2026) [read] | Stability via **filters** (`IsStableOn`); Lyapunov theorem for sets covering continuous, discrete and hybrid systems; finite-gain L^p stability; **small-gain theorem** without well-posedness assumptions; LaSalle; Lie-derivative decay. Library on GitHub. Notes that Mathlib lacks global ODE existence and Carathéodory existence; next goal is passivity. | **Most important neighbour.** It is general and topological; EngFacts is finite-dimensional, algebraic and certificate-oriented. EngFacts' `Core.Dynamics.Stability` overlaps on discrete Lyapunov basics and should eventually reuse or instantiate their definitions. |
| Cassie, *lyapunov-odes-lean*, Zenodo 10.5281/zenodo.20475912 (May 2026) [read] | Lyapunov stability, asymptotic stability (LaSalle step as a hypothesis) and exponential decay via Grönwall for `x' = f(x)`, using `HasDerivAt` like our `ContLTI.IsSolution`. No `sorry`. Lean/Mathlib `v4.28`; MIT. | Complementary continuous-time results; same solution convention. |
| Gillberg & Löfberg, *A kernel proof of the De Cock–De Moor Lyapunov identity*, arXiv:2608.24405 (Aug 2026) [read] | A matrix-theory result (discrete Lyapunov and Sylvester equations, Gramians) with an accompanying Lean 4 formalization; repository to be archived later | Shows interest from control theorists (Löfberg is the YALMIP author) in Lean-checked control mathematics |
| `leanprover/sos` [listing] | Sum-of-squares tactic; rational certificates from CSDP floating-point output, nonnegativity checked by `decide +kernel` | **Direct building block** for exact Lyapunov certificates |

### 4.2 Other systems

| Work | System | Content |
|---|---|---|
| Rouhling, *A Formal Proof in Coq of a Control Function for the Inverted Pendulum*, CPP 2018 [listing]; Cohen & Rouhling, *LaSalle's Invariance Principle in Coq*, ITP 2017 [listing] | Coq + MathComp | Soundness of a nonlinear swing-up controller (Lozano et al.); LaSalle |
| Rashid & Hasan, *Formal Analysis of Linear Control Systems using Theorem Proving*, arXiv:1707.06967; Taqdees & Hasan (Laplace transform, 2013) [listing] | HOL Light | Laplace transform, n-th order **transfer functions**, automatic tactic up to 20th order |
| Fulton et al., KeYmaera X (CADE 2015); Bohrer et al., **VeriPhy**, PLDI 2018 [listing] | dL / KeYmaera X + Isabelle + HOL4/CakeML | Hybrid-system safety proofs down to **verified controller executables** and runtime monitors (ModelPlex) |
| Wang, Jobredeaux, Feron et al., *credible autocoding*, arXiv:1307.2641 and follow-ups (2013–2015) [listing] | Simulink → C (Gene-Auto) + Frama-C/ACSL + PVS | Lyapunov sublevel sets carried as **code invariants**; quadratic only in the prototype |
| Devadze, Magron, Streif, arXiv:2006.09884 [listing] | Minlog | Lyapunov stability via exact rational SOS certificates |

**Implication.** Lyapunov theory in Lean now exists in two general forms. Nobody
covers **LTI state-space realisations with proved interconnection semantics**
(our `series_step`, `parallel_step`, `outputFeedback_step`) or **exact LMI
certificate checking**. Recommended next Control milestone: an exact `P ≻ 0`
(LDLᵀ / Sylvester) checker plus `quadratic_nonincreasing`, giving an
end-to-end "Lyapunov certificate from Python/MATLAB → Lean" pipeline.
**Contact Doll & Shames** early to share definitions.

---

## 5. Structural and civil engineering

| Work | Content | Notes |
|---|---|---|
| Lakmazaheri & Rasdorf, *The analysis and partial synthesis of truss structures via theorem proving*, Engineering with Computers 6 (1990) [listing] | Early AI-era use of theorem proving for truss analysis | Pre-dates modern proof assistants; useful historical citation |
| Boldo, Clément, Faissole, Martin, Mayero, *A Coq formal proof of the Lax–Milgram theorem*, CPP 2017; Lebesgue integration in Coq; *Finite element method: detailed proofs to be formalized in Coq*, arXiv:2410.01538 [listing] | Mathematical foundations of **FEM** (existence/uniqueness of weak solutions, integration; simplicial Lagrange elements in progress; ~21 kLOC) | The only sustained "formal FEM" effort found; full FEM still work in progress |
| Soto Franco & Marshall-Stevens, EllipticPDE (Lean 4, 2026) [read] | Elliptic PDE theory (see §2) | Elasticity is an elliptic system: a future base for continuum mechanics in Lean |
| Rigidity / Laman / Maxwell counting [search] | — | **No proof-assistant formalization found.** Laman's theorem has an inductive Henneberg-move proof suited to formalization. A strong research target for `Core.Graph` + `Civil.Truss.Boundary`. |
| Symbolic matrix structural analysis of plane trusses, arXiv:2411.16573 [listing] | Closed-form symbolic solutions | Symbolic, not machine-checked |

**Engineering-practice context** (what EngFacts complements, not replaces):

* **ASME V&V 10** (guide 2006; standard edition 2019, per listings) defines
  verification (numerical accuracy, e.g. against closed-form or benchmark
  solutions) and validation (model vs. physics) for computational solid
  mechanics [listing]. NAFEMS publishes benchmarks. EngFacts adds a *formal*
  layer for exactly checkable sub-claims such as equilibrium. It does not
  address validation at all, a point `DISCLAIMER.md` must keep making.
* **Automated code-compliance checking**: Zhang & El-Gohary (J. Comput. Civ.
  Eng. 2016) represent building-code requirements as first-order-logic axioms;
  I-SNACC (Yang et al. 2022) reports 95.2% precision and 100% recall on IBC 2015
  Chapter 10 [listing]. Future link: code clauses as Lean predicates over
  verified analysis results.

**Implication.** Structural statics is unoccupied in modern proof assistants. A
publishable research line follows naturally: the equilibrium matrix and its rank,
Maxwell's rule as a proved necessary condition, Laman's theorem, and kinematic
determinacy. These are classical, exactly decidable for rational data, and
useful in practice.

---

## 6. Certificate checking (the EngFacts pattern)

| Work | System | What is certified | Lesson for EngFacts |
|---|---|---|---|
| McConnell, Mehlhorn, Näher, Schweitzer, *Certifying algorithms*, CS Review 2011 | — | General theory | Conceptual basis |
| Necula, *Proof-carrying code*, POPL 1997 | — | Code safety | `VerifiedTruss` is a proof-carrying value |
| **VIPR** format (Cheung, Gleixner, Steffy) and checkers [listing]: reference C++ `viprchk` (unverified); SMT-based checker with a Why3-verified encoding (Wood et al., arXiv:2312.10420); **LeanVIPR**, *Verified Checker for MIP Certificates* (Song, Duong, Nguyen, Ganesh), NeurIPS 2026 workshop poster [read abstract] | C++ / SMT / **Lean 4** | MILP optimality and infeasibility; LeanVIPR proved sound and terminating; backward slicing | **Closest methodological sibling**: public format + reference checker + verified Lean checker. Follow the same recipe: format spec, test corpus, verified checker. |
| Szeider, *VIPR Certificate Construction from Black-Box ILP Solvers* (**vorc**), CP 2026, LIPIcs 52 [read] | Python + any ILP solver | Turns **floating-point** solver answers into exact rational certificates by "cascaded rationalization" (continued fractions at increasing precision) | Same idea as our notebook (`limit_denominator`). Adopt cascaded rationalization in `engfacts_cert`. |
| `leanprover/sos` [listing] | Lean 4 | Polynomial nonnegativity via SOS, `decide +kernel` | Template for Lyapunov certificates |
| lean-smt (Mohamed et al., arXiv:2505.15796) [listing] | Lean 4 + cvc5 | Replays SMT proofs in the kernel (~30% of CPC rules supported) | Alternative route: kernel replay instead of a verified checker |
| Dvorak & Kolmogorov, *Duality theory in linear optimization… formally verified*, arXiv:2409.08119 [listing] | Lean 4 | Farkas-type theorems and LP strong duality over ordered fields | Basis for **LP certificates**, e.g. limit analysis and plastic collapse of frames |
| Tan, Heule, Myreen, **cake_lpr**, TACAS 2021 | CakeML / HOL4 | SAT unsatisfiability proofs | Verified-checker gold standard |
| CeTA; Isabelle `Simplex`/`Farkas` AFP entries; Allamigeon & Katz simplex in Coq [listing] | Isabelle / Coq | Termination proofs; LP | Prior art for verified LP reasoning |

---

## 7. Floating point and verified numerics

| Work | System | Notes |
|---|---|---|
| Flocq (Boldo & Melquiond, ARITH 2011) | Coq/Rocq | IEEE-754 foundation |
| **LAProof** (Kellison, Appel, Tekriwal, Bindel; ARITH 2023; Rocq package v2.0) [listing] | Rocq + VST + VCFloat | Rounding-error bounds for dot products and matrix–vector/matrix products, linked to C BLAS code |
| VCFloat2 [listing] | Rocq | Automatic round-off bounds |
| Immler, *A Verified ODE Solver and the Lorenz Attractor*, JAR 2018 [listing] | Isabelle/HOL | Runge–Kutta + affine arithmetic; certified Tucker's computations |
| FloatSpec (Lean 4 port of Flocq, Lean `v4.29`, active) [listing]; Flean (personal project) [listing]; G. Irving's interval arithmetic (Zulip, 2024; public status unknown) [listing] | Lean 4 | Early-stage Lean floating point |

**Implication.** EngFacts' choice to keep floating point **out of the trusted
base** (exact rationals plus untrusted rationalisation) is right for Lean today.
A future "certificate with error budget" format could use FloatSpec once it
stabilises, or follow the LAProof style of rounding-error bounds.

---

## 8. Certification and regulatory context

* **DO-178C / DO-333** (avionics): DO-333, the formal methods supplement,
  lets applicants claim certification credit for theorem proving, model
  checking and abstract interpretation. FAA and EASA recognise it, but
  formal methods supplement rather than fully replace testing objectives
  [listing; NASA case studies].
* **ASME V&V 10** (computational solid mechanics), §5.
* Practical consequence for EngFacts: a checked certificate can be **evidence**
  in a V&V or assurance case, never a certification by itself. This matches
  `DISCLAIMER.md`.

---

## 9. Recommendations (feed into `docs/roadmap.md`)

1. **Positioning sentence** for README and paper: *"EngFacts is the first
   Lean library for machine-checked structural statics, and provides exact,
   proof-carrying certificate checking for engineering models (trusses, LTI
   systems) usable from any language."*
2. **Civil (highest novelty):** equilibrium matrix and rank; prove Maxwell's
   counting rule necessary; Laman's theorem via Henneberg moves; static
   determinacy certificates; LP-based limit analysis using Lean LP duality.
3. **Control:** exact Lyapunov/LMI certificate checker (LDLᵀ over ℚ), reusing
   `leanprover/sos` ideas; align definitions with Doll & Shames; port
   `outputFeedback` to `WellPosed` with `D ≠ 0`.
4. **Units:** do not grow `Core.Units` further; start a shared-units
   discussion (Bobbin et al., `lean-units`, Physlib).
5. **Certificates:** adopt the VIPR recipe (versioned format, corpus,
   reference and verified checkers); implement vorc-style cascaded
   rationalisation in the Python helper.
6. **Toolchain:** track the toolchains used by Physlib and the control
   libraries; upstream generic lemmas (graph reachability, block-matrix
   `mulVec` identities) to Mathlib to reduce coupling.
7. **Community and venues:** Lean Zulip (PhysLean stream; the "Lean for
   Scientists and Engineers 2024" stream exists in the archive); formal
   methods venues (CPP, ITP, CICM, NFM, FMICS, CP); engineering venues
   (*J. Computing in Civil Engineering*, *Automatica* / IEEE CDC for control).
8. **Contacts worth making:** Doll & Shames (control in Lean), Löfberg (control
   and optimization users), Josephson's group (units), the Physlib maintainers,
   the LeanVIPR authors (shared certificate infrastructure), and Boldo's team
   (formal FEM).

---

## 10. Sources

Lean ecosystem
- SciLean: https://reservoir.lean-lang.org/@lecopivo/scilean
- Physlib / PhysLean: https://reservoir.lean-lang.org/@HEPLean/PhysLean ; HepLean paper https://arxiv.org/abs/2405.08863
- EllipticPDE: https://arxiv.org/abs/2609.32561 ; https://github.com/alejandro-soto-franco/EllipticPDE

Units
- Bobbin et al.: https://arxiv.org/abs/2509.13142
- lean-units: https://reservoir.lean-lang.org/@ecyrbe/lean-units
- ATOMSLab DimensionalAnalysis: https://reservoir.lean-lang.org/@ATOMSLab/DimensionalAnalysis
- Physlib units thread: https://leanprover-community.github.io/archive/stream/479953-PhysLean/topic/physical.20units.html
- Foster & Wolff: https://arxiv.org/abs/2302.07629 ; AFP https://isa-afp.org/browser_info/current/AFP/Physical_Quantities/document.pdf

Control
- Doll & Shames: https://arxiv.org/abs/2607.19727
- lyapunov-odes-lean: https://zenodo.org/records/20475912 ; https://github.com/velvetmonkey/lyapunov-odes-lean
- Gillberg & Löfberg: https://arxiv.org/abs/2608.24405
- leanprover/sos: https://reservoir.lean-lang.org/@leanprover/sos
- Rouhling CPP 2018: https://hal.archives-ouvertes.fr/hal-01639819 ; LaSalle: https://link.springer.com/chapter/10.1007/978-3-319-66107-0_10
- Rashid & Hasan: https://arxiv.org/abs/1707.06967
- VeriPhy: https://logic.kastel.kit.edu/ap/pub/VeriPhy.pdf
- Credible autocoding: https://arxiv.org/abs/1307.2641
- Devadze, Magron, Streif: https://arxiv.org/abs/2006.09884

Structural / FEM
- Lakmazaheri & Rasdorf 1990: https://repository.lib.ncsu.edu/items/d1fda80f-6800-415b-8557-70c02de836ab
- Lax–Milgram in Coq: https://hal.archives-ouvertes.fr/hal-01391578 ; FEM proofs: https://arxiv.org/abs/2410.01538
- Laman / Geiringer–Laman theorem: https://en.wikipedia.org/wiki/Geiringer%E2%80%93Laman_theorem
- Symbolic truss analysis: https://arxiv.org/abs/2411.16573
- ASME V&V 10: https://www.asme.org/To-be-deleted/VVUQ-10-Verification-and-Validation-in-Computational-Solid-Mechanics
- Code compliance: https://par.nsf.gov/biblio/10419685 ; https://polytechnic.purdue.edu/sites/default/files/files/Zhang_and_El-Gohary_Reasoning_Draft.pdf

Certificates
- LeanVIPR: https://neurips.cc/virtual/2026/171498
- vorc (Szeider, CP 2026): https://drops.dagstuhl.de/storage/00lipics/lipics-vol379-cp2026/LIPIcs.CP.2026.52/LIPIcs.CP.2026.52.pdf ; https://github.com/szeider/vorc
- SMT-based VIPR checking: https://arxiv.org/abs/2312.10420
- lean-smt: https://arxiv.org/abs/2505.15796
- LP duality in Lean: https://arxiv.org/abs/2409.08119

Numerics
- LAProof: https://www.cs.princeton.edu/~appel/papers/LAProof.pdf ; https://rocq-prover.org/p/rocq-laproof
- Immler: https://link.springer.com/article/10.1007/s10817-017-9448-y
- FloatSpec: https://reservoir.lean-lang.org/@Beneficial-AI-Foundation/FloatSpec ; Flean: https://github.com/minusgix/flean

Certification
- DO-333 case studies (NASA): https://shemesh.larc.nasa.gov/fm/DO-333-case-studies.html
