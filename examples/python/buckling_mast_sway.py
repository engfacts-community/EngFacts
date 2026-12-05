#!/usr/bin/env python3
"""Does a crooked mast stay within its sway limit under a top load? All data are invented.

Usage:
    python3 buckling_mast_sway.py            # build, check, print a summary
    python3 buckling_mast_sway.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, buckling_certificate

# Three rigid links of 2 m with springs k = 6000 N·m/rad (invented). Reference load P = 1 kN at
# the top: geometric stiffness P·L for each link angle, in kN·m.
K = [[12, -6, 0], [-6, 12, -6], [0, -6, 6]]  # kN·m/rad
KG = [[2, 0, 0], [0, 2, 0], [0, 0, 2]]
LEVEL = F(4, 10)  # top load, kN
CROOK = F(1, 500)  # initial crookedness of each link, rad
LOAD = [LEVEL * 2 * CROOK] * 3  # equivalent moments P L crookedness, kN·m


def solve(A, b):
    """What a solver does: Gaussian elimination with exact fractions."""
    n = len(b)
    M = [[F(x) for x in row] + [F(y)] for row, y in zip(A, b)]
    for i in range(n):
        for j in range(i + 1, n):
            r = M[j][i] / M[i][i]
            M[j] = [x - r * y for x, y in zip(M[j], M[i])]
    u = [F(0)] * n
    for i in reversed(range(n)):
        u[i] = (M[i][n] - sum(M[i][j] * u[j] for j in range(i + 1, n))) / M[i][i]
    return u


A = [[K[i][j] - LEVEL * KG[i][j] for j in range(3)] for i in range(3)]
U = solve(A, LOAD)


def cert(level, u, limit=F(1, 50)):
    return buckling_certificate(K=K, KG=KG, factor=F(59, 100), level=level, load=LOAD,
                                displacement=u, limit=limit)


GOOD = {"buckling_mast_sway": cert(LEVEL, U)}
BAD = {"buckling_mast_sway_above": cert(F(7, 10), U)}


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
