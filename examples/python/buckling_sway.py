#!/usr/bin/env python3
"""How far does a slightly crooked column sway under its load? All data are invented.

Usage:
    python3 buckling_sway.py            # build, check, print a summary
    python3 buckling_sway.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, buckling_certificate

# Two rigid links of length 1 m with rotational springs k = 1000 N·m/rad at the base and the joint
# (invented). Reference load P = 1 N, so the load factor is the axial load in N.
K = [[2000, -1000], [-1000, 1000]]
KG = [[1, 0], [0, 1]]
LEVEL = 300  # axial load, N
# An initial crookedness of 1/300 rad in each link acts like the extra moments P x crookedness.
LOAD = [F(LEVEL, 300), F(LEVEL, 300)]


def solve(level, load):
    """What a solver does: solve (K - level KG) u = load (2 x 2, exact)."""
    a, b = K[0][0] - level * KG[0][0], K[0][1] - level * KG[0][1]
    c, d = K[1][0] - level * KG[1][0], K[1][1] - level * KG[1][1]
    det = F(a * d - b * c)
    return [(d * load[0] - b * load[1]) / det, (a * load[1] - c * load[0]) / det]


U = solve(LEVEL, LOAD)  # second order: includes the softening by the load
U1 = solve(0, LOAD)  # first order: ignores it


def cert(u, limit):
    return buckling_certificate(K=K, KG=KG, factor=380, level=LEVEL, load=LOAD, displacement=u,
                                limit=limit)


GOOD = {"buckling_sway": cert(U, F(2, 100))}
BAD = {"buckling_sway_first_order": cert(U1, F(2, 100)),
       "buckling_sway_limit": cert(U, F(1, 100))}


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
