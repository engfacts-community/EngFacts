#!/usr/bin/env python3
"""Certify lower bounds on natural frequencies.

A three-storey shear frame (floor masses ``m``, storey stiffnesses ``k``) and
a machine on an elastic foundation (two degrees of freedom).
``frequency_certificate`` finds the largest ``λ`` with ``K − λ M`` positive
definite by bisection with exact ``LDLᵀ`` factorisations (no eigenvalue
solver), rounds it down, and Lean proves that **every** natural frequency
satisfies ``ω² ≥ λ``, i.e. ``f ≥ √λ / 2π``. This is the form of
serviceability requirements such as "the first frequency is above 2 Hz".

A trial mode shape from a few steps of exact inverse iteration adds an upper
bound: its Rayleigh quotient ``R(φ)`` bounds the smallest ``ω²`` from above
(Rayleigh–Ritz), so the fundamental period is enclosed in a narrow interval,
which is what response-spectrum analysis needs.

A certificate claiming a larger ``λ`` than the structure has must be
rejected.

Usage:
    python3 vibration.py            # build, check, print a summary
    python3 vibration.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, frequency_certificate


def shear_frame(m: list[F], k: list[F]) -> tuple[list[list[F]], list[list[F]]]:
    """Floors 1..n; storey j joins floor j-1 (ground for j = 0) and floor j."""
    n = len(m)
    M = [[m[i] if i == j else F(0) for j in range(n)] for i in range(n)]
    K = [[F(0)] * n for _ in range(n)]
    for j in range(n):
        K[j][j] += k[j]
        if j + 1 < n:
            K[j][j] += k[j + 1]
            K[j][j + 1] -= k[j + 1]
            K[j + 1][j] -= k[j + 1]
    return M, K


SYSTEMS = {
    # masses [kg], storey stiffnesses [N/m]
    "shear_frame3": shear_frame([F(20000), F(20000), F(15000)],
                                [F(40_000_000), F(35_000_000), F(30_000_000)]),
    # machine (2 t) on a foundation block (8 t): springs 2e6 N/m and 5e7 N/m
    "machine_foundation": shear_frame([F(8000), F(2000)], [F(50_000_000), F(2_000_000)]),
}


def main() -> int:
    certs = {name: frequency_certificate(M, K, trial_iterations=4) for name, (M, K) in SYSTEMS.items()}
    for name, c in certs.items():
        lam = F(c["lambda"]["num"], c["lambda"]["den"])
        f_min = math.floor(math.sqrt(lam) / (2 * math.pi) * 1000) / 1000  # round down: a bound
        print(f"{name:20s} certified ω² ≥ {lam} rad²/s², i.e. f ≥ {f_min:.3f} Hz")
    bad = {}
    c = copy.deepcopy(certs["shear_frame3"])
    c["lambda"] = {"num": c["lambda"]["num"] * 2, "den": c["lambda"]["den"]}
    bad["lambda_too_large"] = c
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        if res.ok and res.upper:
            lo, hi = float(F(res.lam)), float(F(res.upper))
            print(f"{name:34s} {res.verdict}: ω₁² ∈ [{lo:.2f}, {hi:.2f}] rad²/s², "
                  f"T₁ ∈ [{2 * math.pi / math.sqrt(hi):.5f}, {2 * math.pi / math.sqrt(lo):.5f}] s")
        else:
            print(f"{name:34s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_frequency_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_frequency_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
