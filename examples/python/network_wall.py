#!/usr/bin/env python3
"""Does a wall with a thermal bridge stay above the dew point inside? All data are invented.

Usage:
    python3 network_wall.py            # build, check, print a summary
    python3 network_wall.py --write    # also refresh examples/certificates/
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


# Nodes: 0 inner surface, 1 middle of the wall, 2 inner surface at a steel bracket, 3 middle there.
# Fixed: node 4 indoor air 20 °C, node 5 outdoor air -5 °C. Conductances in W/K (invented).
FIXED = [20, -5]
SOURCES = [0, 0, 0, 0]


def wall(bracket=F(4, 10)):
    br = [(4, 0, F(77, 10)), (0, 1, F(5, 10)), (1, 5, F(5, 10)),
          (4, 2, F(77, 10)), (2, 3, bracket), (3, 5, bracket),
          (0, 2, F(1, 10)), (1, 3, F(1, 10))]
    v = float_solve(4, FIXED, br, SOURCES)
    # The inner surfaces (nodes 0 and 2) must stay above 12 °C, the dew point of the room (an
    # input): the certificate bounds -T ≤ -12. The middle nodes get no real limit (-T ≤ 10).
    return potential_network_certificate(free=4, fixed=[-x for x in FIXED],
                                         branches=br, sources=SOURCES, v=[-F(x) for x in v],
                                         node_limit=[-12, 10, -12, 10])


GOOD = {"network_wall": wall()}
BAD = {"network_wall_bridge": wall(bracket=F(40, 1))}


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
