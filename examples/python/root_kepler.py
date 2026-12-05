#!/usr/bin/env python3
"""Where is a satellite on its orbit (Kepler equation)? All data are invented.

Usage:
    python3 root_kepler.py            # build, check, print a summary
    python3 root_kepler.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, root_certificate, sin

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


E, MEAN, ECC = inp(0), inp(1), inp(2)
KEPLER = E - ECC * sin(E) - MEAN  # eccentric anomaly E from the mean anomaly M, radians
M_, E_ = F(1, 1), F(3, 10)  # mean anomaly and eccentricity (invented)


def g(e):
    return e - float(E_) * math.sin(e) - float(M_)


LO, HI = bracket(bisect(g, 0, 3))


def cert(lo, hi):
    return root_certificate(formula=KEPLER, inputs=[("E", lo, hi), ("M", M_, M_), ("e", E_, E_)],
                            unknown=0, unique=True)


# The slope 1 - e cos(E) is above 0 for e < 1, so the root is the only one.
GOOD = {"root_kepler": cert(LO, HI)}
BAD = {"root_kepler_wrong": cert(LO + F(1, 100), HI + F(1, 100))}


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
