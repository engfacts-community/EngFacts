#!/usr/bin/env python3
"""Small grid in alternating current. All data are invented.

Usage:
    python3 ac_grid.py            # build, check, print a summary
    python3 ac_grid.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, ac_grid_certificate

LINES = [(0, 1, F(1, 100), F(1, 10)), (1, 2, F(2, 100), F(15, 100)), (0, 2, F(1, 100), F(12, 100))]
ASKED = [None, (F(-1, 2), F(-1, 5)), (F(-3, 10), F(-1, 10))]


def solve(steps=200):
    """Voltages of the loads, by repeated substitution in floating point, then rounded."""
    y = [[0j] * 3 for _ in range(3)]
    for u, v, r, x in LINES:
        a = 1 / complex(r, x)
        y[u][v] -= a
        y[v][u] -= a
        y[u][u] += a
        y[v][v] += a
    e = [1 + 0j] * 3
    for _ in range(steps):
        for i in (1, 2):
            power = complex(*map(float, ASKED[i]))
            rest = sum(y[i][j] * e[j] for j in range(3) if j != i)
            e[i] = (power.conjugate() / e[i].conjugate() - rest) / y[i][i]
    return [(F(round(z.real * 10**7), 10**7), F(round(z.imag * 10**7), 10**7)) for z in e]


def grid(limit=1, low=F(9, 10), tolerance=F(1, 10000), shift=0):
    """Bus 0 gives what the two loads need (per-unit values)."""
    buses = [(e + (shift if i == 1 else 0), f, ASKED[i]) for i, (e, f) in enumerate(solve())]
    return ac_grid_certificate(buses, [(*ln, limit) for ln in LINES], tolerance=tolerance, low=low,
                               high=F(11, 10))


GOOD = {"ac_grid": grid()}
BAD = {"ac_grid_current": grid(limit=F(3, 10)), "ac_grid_voltage": grid(low=F(99, 100)),
       "ac_grid_power": grid(shift=F(1, 100)), "ac_grid_tolerance": grid(tolerance=-1)}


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
