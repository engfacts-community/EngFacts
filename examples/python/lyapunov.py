#!/usr/bin/env python3
"""Certify exponential stability of discrete-time linear systems.

For ``x[k+1] = A x[k]``, ``lyapunov_certificate`` (untrusted Python, exact
``Fraction`` arithmetic) solves the discrete Lyapunov equation
``AᵀPA − P = −I`` and factorises ``P − εI`` and ``ρP − AᵀPA`` as ``L·diag(D)·Lᵀ``.
Lean checks the certificate exactly; on success the library theorems give

    V(x_k) ≤ ρᵏ V(x_0)      and      (x_k)_i² ≤ ρᵏ V(x_0) / ε,

with ``V(x) = xᵀPx``, and convergence of every state to 0.

Systems:
* a mass-spring-damper discretised with forward Euler;
* a double integrator under state feedback ``u = −K x`` (closed loop ``A − BK``);
* a 3-state coupled system;
* an unstable system, for which no certificate exists.

Usage:
    python3 lyapunov.py            # build, check, print a summary
    python3 lyapunov.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, lyapunov_certificate


def mass_spring_damper(h=F(1, 10), k=F(1), c=F(1, 2), m=F(1)):
    """Forward-Euler discretisation of m x'' + c x' + k x = 0 (state: x, x')."""
    return [[F(1), h], [-k / m * h, 1 - c / m * h]]


def double_integrator_feedback(h=F(1), K=(F(1, 4), F(7, 8))):
    """Closed loop A − B K of the sampled double integrator.

    With h = 1 and K = (1/4, 7/8) both closed-loop poles are at 1/2."""
    A = [[F(1), h], [F(0), F(1)]]
    B = [h * h / 2, h]
    return [[A[i][j] - B[i] * K[j] for j in range(2)] for i in range(2)]


def coupled3():
    return [[F(1, 2), F(1, 3), F(0)], [F(0), F(1, 2), F(1, 4)], [F(1, 5), F(0), F(1, 3)]]


def unstable():
    return [[F(11, 10), F(1, 10)], [F(0), F(9, 10)]]  # eigenvalue 1.1


SYSTEMS = {
    "mass_spring_damper": mass_spring_damper(),
    "double_integrator_feedback": double_integrator_feedback(),
    "coupled3": coupled3(),
}


def tampered(certs: dict[str, dict]) -> dict[str, dict]:
    """Wrong certificates the checker must reject."""
    bad = {}
    c = copy.deepcopy(certs["double_integrator_feedback"])
    c["A"] = [[{"num": 11, "den": 10}, {"num": 1, "den": 10}], [{"num": 0, "den": 1}, {"num": 9, "den": 10}]]
    bad["wrong_system"] = c  # certificate of another (stable) system reused for an unstable A
    c = copy.deepcopy(certs["mass_spring_damper"])
    c["rho"] = {"num": 1, "den": 1}
    bad["rho_one"] = c
    c = copy.deepcopy(certs["coupled3"])
    c["D2"][0]["num"] = -c["D2"][0]["num"]
    bad["negative_pivot"] = c
    return bad


def main() -> int:
    certs = {name: lyapunov_certificate(A) for name, A in SYSTEMS.items()}
    for name, c in certs.items():
        rho = F(c["rho"]["num"], c["rho"]["den"])
        print(f"{name:28s} n = {len(c['A'])}, certified rate rho = {rho} ≈ {float(rho):.4f}")
    try:
        lyapunov_certificate(unstable())
        print("unstable system: UNEXPECTED certificate")
        return 1
    except ValueError as e:
        print(f"{'unstable':28s} no certificate: {e}")
    bad = tampered(certs)
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(tampered) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        status = f"{res.verdict} (rho = {res.rho})" if res.ok else f"REJECTED: {res.error}"
        print(f"{name:40s} {status}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_lyapunov_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_lyapunov_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
