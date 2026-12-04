#!/usr/bin/env python3
"""Does a three-bar hanger carry 1.5 times its load? All data are invented.

Usage:
    python3 plastic_collapse.py            # build, check, print a summary
    python3 plastic_collapse.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, plastic_collapse_certificate

# A node hung from three bars: one vertical, two at slopes 3-4-5. Each carries 10 kN.
A = [[0, F(3, 5), F(-3, 5)], [1, F(4, 5), F(4, 5)]]  # rows: x and y at the node
CAP = [10, 10, 10]
P = [0, 1]  # 1 kN down, pulling the bars


def hanger(s=(10, 10, 10), required=20):
    """Static factor 26 (all bars at capacity); mechanism: the node moves down."""
    return plastic_collapse_certificate(A=A, capacity=CAP, p=P, factor=26, s=list(s), v=[0, 1],
                                        required=required)


GOOD = {"plastic_collapse": hanger()}
BAD = {"plastic_collapse_required": hanger(required=30),
       "plastic_collapse_over": hanger(s=(12, 9, 9))}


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
