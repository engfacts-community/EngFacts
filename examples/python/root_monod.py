#!/usr/bin/env python3
"""At what food concentration do bacteria grow fast enough (Monod curve)? All data are invented.

Usage:
    python3 root_monod.py            # build, check, print a summary
    python3 root_monod.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, root_certificate

def bisect(g, a, b, steps=60):
    """What a solver does: find a root of g between a and b in floating point."""
    for _ in range(steps):
        m = (a + b) / 2
        if (g(a) <= 0) == (g(m) <= 0):
            a = m
        else:
            b = m
    return (a + b) / 2



S, MU, KS = inp(0), inp(1), inp(2)
TARGET = F(3, 10)  # growth rate wanted, 1/h (invented)
# Monod growth rate mu S / (Ks + S) minus the target (S and Ks in g/L, mu in 1/h)
GAP = MU * S / (KS + S) - TARGET
MU_RANGE = ("max growth rate 1/h", F(4, 10), F(6, 10))
KS_RANGE = ("half-rate food g/L", 1, 3)


def g(s, mu, ks):
    return mu * s / (ks + s) - float(TARGET)


# For every mu and Ks in their ranges, the food concentration needed lies in this range.
LO = F(bisect(lambda s: g(s, 0.6, 1), 0, 20) - 0.01).limit_denominator(1000)
HI = F(bisect(lambda s: g(s, 0.4, 3), 0, 20) + 0.01).limit_denominator(1000)

# The growth rate rises with the food, so the concentration found is the only one. On the whole
# box the slope range is too wide (S appears twice); the checker cuts the ranges into pieces.
GOOD = {"root_monod": root_certificate(formula=GAP, inputs=[("food g/L", LO, HI), MU_RANGE,
                                                            KS_RANGE], unknown=0, unique=True)}
# A target the bacteria cannot reach in this food range: no sign change, refused.
BAD = {"root_monod_too_fast": root_certificate(
    formula=MU * S / (KS + S) - F(65, 100), inputs=[("food g/L", LO, HI), MU_RANGE, KS_RANGE],
    unknown=0, unique=True)}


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
