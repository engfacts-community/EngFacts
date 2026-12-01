#!/usr/bin/env python3
"""Certify exponential stability of continuous-time linear systems.

For ``ẋ = A x``, ``ct_lyapunov_certificate`` (untrusted Python, exact
``Fraction`` arithmetic) solves the Lyapunov equation ``AᵀP + PA = −I`` and
factorises ``P − εI`` and ``−(AᵀP + PA) − 2αP`` as ``L·diag(D)·Lᵀ``. Lean
checks the certificate exactly; on success the library theorems give, for
every real solution,

    V(x(t)) ≤ e^{−2αt} V(x(0))      and      x(t)_i² ≤ e^{−2αt} V(x(0)) / ε,

with ``V(x) = xᵀPx``, and convergence of every state to 0.

Systems:
* a mass-spring-damper ``m x'' + c x' + k x = 0``;
* a series RLC circuit (capacitor voltage, inductor current);
* a 3-state coupled system;
* an undamped oscillator, for which no certificate exists.

Usage:
    python3 lyapunov_continuous.py            # build, check, print a summary
    python3 lyapunov_continuous.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, ct_lyapunov_certificate


def mass_spring_damper(m=F(1), c=F(1, 2), k=F(1)):
    """m x'' + c x' + k x = 0, state (x, x')."""
    return [[F(0), F(1)], [-k / m, -c / m]]


def rlc_circuit(R=F(2), L=F(1, 2), C=F(1, 4)):
    """Series RLC: C v' = i, L i' = −v − R i; state (v, i)."""
    return [[F(0), 1 / C], [-1 / L, -R / L]]


def coupled3():
    return [[F(-1), F(1, 2), F(0)], [F(0), F(-2), F(1)], [F(1, 3), F(0), F(-3, 2)]]


def undamped_oscillator():
    return [[F(0), F(1)], [F(-1), F(0)]]  # eigenvalues ±i: stable, not exponentially


SYSTEMS = {
    "mass_spring_damper": mass_spring_damper(),
    "rlc_circuit": rlc_circuit(),
    "coupled3": coupled3(),
}


def tampered(certs: dict[str, dict]) -> dict[str, dict]:
    """Wrong certificates the checker must reject."""
    bad = {}
    c = copy.deepcopy(certs["mass_spring_damper"])
    c["A"] = [[{"num": 0, "den": 1}, {"num": 1, "den": 1}], [{"num": -1, "den": 1}, {"num": 0, "den": 1}]]
    bad["wrong_system"] = c  # reused for the undamped oscillator
    c = copy.deepcopy(certs["rlc_circuit"])
    c["alpha"] = {"num": 0, "den": 1}
    bad["alpha_zero"] = c
    c = copy.deepcopy(certs["coupled3"])
    c["D1"][1]["num"] = -c["D1"][1]["num"]
    bad["negative_pivot"] = c
    return bad


def main() -> int:
    certs = {name: ct_lyapunov_certificate(A) for name, A in SYSTEMS.items()}
    for name, c in certs.items():
        alpha = F(c["alpha"]["num"], c["alpha"]["den"])
        print(f"{name:28s} n = {len(c['A'])}, certified decay rate alpha = {alpha} ≈ {float(alpha):.4f}")
    try:
        ct_lyapunov_certificate(undamped_oscillator())
        print("undamped oscillator: UNEXPECTED certificate")
        return 1
    except ValueError as e:
        print(f"{'undamped oscillator':28s} no certificate: {e}")
    bad = tampered(certs)
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(tampered) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(tampered)")
        status = f"{res.verdict} (alpha = {res.alpha})" if res.ok else f"REJECTED: {res.error}"
        print(f"{name:40s} {status}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_ctlyapunov_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_ctlyapunov_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
