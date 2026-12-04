#!/usr/bin/env python3
"""Is the rate of return of a project right? All data are invented.

Usage:
    python3 root_irr.py            # build, check, print a summary
    python3 root_irr.py --write    # also refresh examples/certificates/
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


R_ = inp(0)
NPV = -1000 + 400 / (1 + R_) + 400 / (1 + R_) ** 2 + 400 / (1 + R_) ** 3  # invest 1000, get 400 a year


def g(r):
    return -1000 + sum(400 / (1 + r) ** k for k in (1, 2, 3))


ROOT = bisect(g, 0.0, 0.5)
LO, HI = bracket(ROOT)


GOOD = {"root_irr": root_certificate(formula=NPV, inputs=[("rate", LO, HI)], unknown=0)}
BAD = {"root_irr_claimed_12pc": root_certificate(formula=NPV, inputs=[("rate", F(12, 100), F(121, 1000))], unknown=0)}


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
