#!/usr/bin/env python3
"""Is an ore blend the cheapest that meets the tonnage and metal targets? All data are invented.

Usage:
    python3 lp_blend.py            # build, check, print a summary
    python3 lp_blend.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, lp_optimal_certificate

# Two ores (t): cost 30 and 50 per t; metal grade 1 % and 3 %. Needs 100 t and 2 t of metal.
A = [[1, 1], [F(1, 100), F(3, 100)]]
B = [100, 2]
C = [30, 50]
Y = [20, 1000]  # prices of the two constraints (the dual solution)


GOOD = {"lp_blend": lp_optimal_certificate(A=A, b=B, c=C, x=[50, 50], y=Y, gap=0)}
BAD = {"lp_blend_rich_only": lp_optimal_certificate(A=A, b=B, c=C, x=[0, 100], y=Y, gap=0)}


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
