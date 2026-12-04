#!/usr/bin/env python3
"""Is a floating-point answer close enough to the exact one? All data are invented.

Usage:
    python3 linear_system.py            # build, check, print a summary
    python3 linear_system.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, linear_system_certificate

# Three springs in a row, 1000 N/m each, the last end loaded with 100 N.
Ks = [[2000, -1000, 0], [-1000, 2000, -1000], [0, -1000, 1000]]
f = [0, 0, 100]
v = [F(0.1), F(0.2), F(0.3)]  # floating-point answer of a solver (binary fractions)
R = [[F(0.001), F(0.001), F(0.001)], [F(0.001), F(0.002), F(0.002)], [F(0.001), F(0.002), F(0.003)]]

# A heat network whose matrix is diagonally dominant: no R needed.
Kh = [[4, -1], [-1, 4]]


GOOD = {"linear_system": linear_system_certificate(K=Ks, f=f, v=v, R=R, limit=[F(35, 100)] * 3),
        "linear_system_diagonal": linear_system_certificate(K=Kh, f=[3, 3],
                                                            v=[F(1.0000001), F(0.9999999)])}
BAD = {"linear_system_limit": linear_system_certificate(K=Ks, f=f, v=v, R=R,
                                                        limit=[F(35, 100), F(35, 100), F(25, 100)]),
       "linear_system_no_r": linear_system_certificate(K=Ks, f=f, v=v)}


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
