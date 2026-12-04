#!/usr/bin/env python3
"""At what temperature does a sunlit roof settle, for every wind? All data are invented.

Usage:
    python3 root_roof.py            # build, check, print a summary
    python3 root_roof.py --write    # also refresh examples/certificates/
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


T, H = inp(0), inp(1)
SIGMA = F(567, 10**10)  # Stefan–Boltzmann constant, 5.67e-8 W/(m²·K⁴)
# Sun absorbed = radiation out + convection: 0.7 × 800 = 0.9 σ (T⁴ − 290⁴) + h (T − 300)
BALANCE = F(7, 10) * 800 - F(9, 10) * SIGMA * (T ** 4 - 290 ** 4) - H * (T - 300)


def g(t, h):
    return 0.7 * 800 - 0.9 * 5.67e-8 * (t ** 4 - 290 ** 4) - h * (t - 300)


# For every wind coefficient h from 10 to 12 W/(m²·K), the root lies in the range found below.
LO = F(bisect(lambda t: -g(t, 12), 250, 500) - 0.01).limit_denominator(1000)
HI = F(bisect(lambda t: -g(t, 10), 250, 500) + 0.01).limit_denominator(1000)


GOOD = {"root_roof": root_certificate(formula=BALANCE, inputs=[("T", LO, HI), ("h", 10, 12)], unknown=0)}
BAD = {"root_roof_too_narrow": root_certificate(formula=BALANCE, inputs=[("T", LO, LO + F(1, 10)), ("h", 10, 12)],
                                                unknown=0)}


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
