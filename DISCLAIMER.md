# Disclaimer and responsible use

**Read this before using EngFacts for anything that affects a real structure,
machine, control system or person.**

## 1. No warranty, no liability

EngFacts is distributed under the Apache License 2.0. As stated in sections 7
and 8 of that license, it is provided **"AS IS", WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND**, and in no event shall the authors or contributors be
liable for any damages arising from its use. This document does not modify the
license; it explains what that means in engineering practice.

## 2. EngFacts is not an engineer

EngFacts does **not** design, approve, certify or sign off on anything. It is
not a substitute for:

* the judgement of a qualified, and where required licensed or chartered,
  professional engineer;
* design codes and standards (e.g. Eurocodes, ACI, AISC, ASCE 7, IEC 61508,
  ISO 26262) and the safety factors, load combinations and partial factors
  they prescribe;
* independent design checks, peer review, testing, inspection and approval by
  the competent authority.

Nothing in EngFacts, its documentation, examples or paper is professional
engineering advice.

## 3. What a proof or a verified certificate actually means

A Lean proof, or a certificate accepted by `engfacts-check`, establishes a
**mathematical** statement about a **mathematical model**: for example, "for
the node coordinates, elements, loads, supports and force densities in this
file, every node is in exact static equilibrium in the pin-jointed
force-density model."

It does **not** establish that:

* the model represents the real system (geometry, connectivity, boundary
  conditions, load paths, units, sign conventions, idealisations such as pin
  joints or linear time invariance);
* the inputs are correct (loads, load combinations, material data, dimensions,
  sensor and actuator data);
* the system is safe: member strength, **buckling**, fatigue, deflection and
  serviceability, connection design, dynamic and seismic effects, temperature,
  creep, corrosion, construction stages, robustness, and controller
  implementation issues (sampling, quantisation, saturation, delays,
  floating-point effects) are outside the scope of the current models unless a
  theorem explicitly says otherwise;
* a truss **design** certificate means the design complies with a design
  code: it checks member strength against the allowable stress you give and
  elastic (Euler) buckling of pin-ended members with your safety factor,
  nothing else (no inelastic buckling, imperfections, connections, local or
  lateral-torsional buckling, self-weight, fatigue, or code partial factors);
* a truss certified **stable** is safe or stiff enough: stability
  certificates concern first-order (small-displacement) statics of an ideal
  pin-jointed model with exact coordinates. A nearly singular truss is
  still "stable" in this sense; strength, buckling, deflection and
  imperfection sensitivity are not addressed. The absence of an assembly
  sequence proves nothing: assembly certificates are a sufficient condition
  only;
* a system certified **exponentially stable** by a Lyapunov certificate is
  stable in practice: the statement concerns the exact linear model
  `x[k+1] = A x[k]` or `ẋ = A x`; sampling, discretisation, quantisation, saturation, delays, nonlinear
  effects, model uncertainty and the controller's floating-point
  implementation are not covered. With a `disturbance` field, the bound
  covers additive disturbances within the stated bounds, and only if the
  actual rounding or quantisation error of the implementation is within
  them; the one-sample-delay model (`Electrical.Control.Delay`) holds only if
  the control task always completes within one sampling period, a timing
  guarantee that EngFacts assumes and does not check;
* the **medical** (pharmacokinetics) module is a textbook model, **not
  medical advice**: it must never be used to choose doses for patients;
  real dosing depends on absorption, nonlinear elimination, interactions and
  patient variability;
* the **food** thermal-processing module is **not a process approval**:
  commercial sterilisation must be established and validated by a
  qualified process authority under the applicable regulations; cold-spot
  temperatures, heat penetration and non-log-linear survival are not
  covered;
* the **chemostat**, **enzyme**, **treatment-train**, **composite** and
  **nanoscale** modules state properties of idealised models (steady
  states, independent stages, Voigt/Reuss estimates rather than the true
  effective modulus, one-dimensional infinite wells); they do not predict
  the behaviour of a real plant, material or device;
* a **pipe network** state certified within a tolerance is close to the exact
  solution of the network equations, or meets pressure requirements: the
  certificate concerns the given state of a steady, incompressible model
  with constant resistances (no pumps, valves, minor losses or transients);
* a **DC power flow** certificate means the AC grid is secure: it concerns
  the lossless DC approximation; an N−1 certificate covers single line
  outages with unchanged injections and single generator outages with
  redispatch by participation factors only (no N−2, ramping limits,
  protection, dynamics, voltage or reactive power limits);
* a **vibration-decay** certificate bounds the real damping: the rate
  concerns the linear model with the given `M`, `C`, `K` (damping models are
  notoriously uncertain);
* a **forced-vibration** certificate bounds the real vibration: it concerns
  the steady state of the linear model under one harmonic load (no
  transients, other frequencies, or modelling errors of `M`, `C`, `K`);
* a **natural-frequency** certificate holds for the built structure: it
  concerns the given mass and stiffness matrices, whose modelling errors are
  not covered;
* a **static-equilibrium** certificate validates an analysis: it checks the
  balance of the stated loads and reactions only, not internal forces,
  deformations or the load model;
* a **cash-flow** certificate is financial advice: it concerns the stated
  cash flows and rate (no taxes, inflation, uncertainty or financing terms);
* the software that produced or will consume the certificate is correct, or
  that the certificate you checked is the one actually used.

A verified certificate is a strong guard against **arithmetic and
consistency errors** in a solver's output. It removes one class of failure.
It does not remove the others.

## 4. The trusted base

When you rely on a result, you rely on:

* the Lean 4 kernel and the axioms `propext`, `Quot.sound`,
  `Classical.choice` (the library contains no `sorry` and no `native_decide`);
* the **statements** of the definitions and theorems in `EngFacts/` meaning
  what you think they mean. Read them: a correct proof of the wrong statement
  is worthless;
* for `engfacts-check`: the JSON parser and the mapping from JSON fields to
  typed Lean objects in `EngFacts/Cert/Civil/Truss/Equilibrium.lean`, the Lean compiler and
  interpreter, and your operating system;
* for the cross-language examples: nothing in the example solvers. They are
  deliberately untrusted, which is the point.

## 5. Your responsibilities

If you use EngFacts in an engineering workflow, you are responsible for:

1. validating that the formal model is appropriate for your application;
2. reviewing the Lean statements you rely on, and pinning the exact EngFacts,
   Lean and Mathlib versions;
3. keeping certificates, inputs and results traceable and under configuration
   control;
4. having all designs checked and approved by qualified professionals under
   the applicable codes and regulations.

## 6. Reporting problems

If you find a statement in EngFacts that is wrong, misleading, or easy to
misread in a way that could cause harm, please open an issue labelled
**`soundness`** (see `CONTRIBUTING.md`). Such reports are treated as the
highest priority.
