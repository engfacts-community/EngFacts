#!/usr/bin/env python3
"""Does a resistor ladder stay within its current ratings? All data are invented.

Usage:
    python3 potential_network.py            # build, check, print a summary
    python3 potential_network.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, potential_network_certificate

def build(free, fixed, branches, sources):
    """The network matrix K and right-hand side f, in floating point."""
    K = [[0.0] * free for _ in range(free)]
    f = [float(s) for s in sources]
    for a, b, g, *_ in branches:
        for p, o in ((a, b), (b, a)):
            if p < free:
                K[p][p] += float(g)
                if o < free:
                    K[p][o] -= float(g)
                else:
                    f[p] += float(g) * float(fixed[o - free])
    return K, f


def solve(K, f):
    """What a solver does: Gaussian elimination in floating point."""
    n = len(f)
    K = [row[:] for row in K]
    f = f[:]
    for c in range(n):
        for r in range(c + 1, n):
            m = K[r][c] / K[c][c]
            for k in range(c, n):
                K[r][k] -= m * K[c][k]
            f[r] -= m * f[c]
    v = [0.0] * n
    for r in reversed(range(n)):
        v[r] = (f[r] - sum(K[r][k] * v[k] for k in range(r + 1, n))) / K[r][r]
    return v


def float_solve(free, fixed, branches, sources):
    return solve(*build(free, fixed, branches, sources))


def float_inverse(free, fixed, branches, sources):
    """An approximate inverse of K, column by column."""
    K, _ = build(free, fixed, branches, sources)
    cols = [solve(K, [1.0 if i == j else 0.0 for i in range(free)]) for j in range(free)]
    return [[F(cols[j][i]) for j in range(free)] for i in range(free)]


# Nodes 0, 1, 2 are free; node 3 is the 10 V supply, node 4 is ground (conductances in siemens).
FIXED = [10, 0]
SOURCES = [0, 0, 0]


def ladder(rating=F(5, 1000)):
    br = [(3, 0, F(1, 1000), rating), (0, 1, F(1, 2000), rating), (0, 4, F(1, 2000), rating),
          (1, 2, F(1, 1000), rating), (1, 4, F(1, 2000), rating), (2, 4, F(1, 1000), rating)]
    v = float_solve(3, FIXED, br, SOURCES)
    return potential_network_certificate(free=3, fixed=FIXED, branches=br, sources=SOURCES,
                                         v=[F(x) for x in v])


GOOD = {"potential_network": ladder()}
BAD = {"potential_network_rating": ladder(rating=F(2, 1000))}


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
