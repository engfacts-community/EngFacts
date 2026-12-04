#!/usr/bin/env python3
"""Is the friction factor of a pipe right (Colebrook equation)? All data are invented.

Usage:
    python3 root.py            # build, check, print a summary
    python3 root.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, log, root_certificate, sqrt

def bisect(g, a, b, steps=60):
    """What a solver does: find a root of g between a and b in floating point."""
    for _ in range(steps):
        m = (a + b) / 2
        if (g(a) <= 0) == (g(m) <= 0):
            a = m
        else:
            b = m
    return (a + b) / 2


def bracket(t, width=1e-9):
    """Fractions just below and above the solver's root."""
    return F(t - width).limit_denominator(10**12), F(t + width).limit_denominator(10**12)


F_, RE, REL = inp(0), inp(1), inp(2)
# Colebrook: 1 / √f + 2 log10(ε / 3.7 D + 2.51 / (Re √f)) = 0
COLEBROOK = 1 / sqrt(F_) + 2 * log(REL / F(37, 10) + F(251, 100) / (RE * sqrt(F_))) / log(10)
RE_, REL_ = 100000, F(1, 10000)  # Reynolds number and relative roughness ε / D (invented)


def g(f):
    return 1 / math.sqrt(f) + 2 * math.log10(float(REL_) / 3.7 + 2.51 / (RE_ * math.sqrt(f)))


ROOT = bisect(g, 0.005, 0.1)
LO, HI = bracket(ROOT)


def cert(lo, hi):
    return root_certificate(formula=COLEBROOK, inputs=[("f", lo, hi), ("Re", RE_, RE_), ("roughness", REL_, REL_)],
                            unknown=0)


GOOD = {"root": cert(LO, HI)}
BAD = {"root_wrong": cert(LO + F(1, 1000), HI + F(1, 1000))}


def main() -> int:
    results = check(list(GOOD.values()) + list(BAD.values()))
    names = list(GOOD) + [f"(should fail) {k}" for k in BAD]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", GOOD), ("invalid", BAD)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
