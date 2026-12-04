#!/usr/bin/env python3
"""Is a three-link mast stable under its top load? All data are invented.

Usage:
    python3 buckling_tower.py            # build, check, print a summary
    python3 buckling_tower.py --write    # also refresh examples/certificates/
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
TRIAL = [F(4339, 10000), F(7818, 10000), 1]  # sin(kπ/7) shape


def mast(required=F(5, 10)):
    return buckling_certificate(K=K, KG=KG, factor=F(59, 100), trial=TRIAL, required=required)


GOOD = {"buckling_tower": mast()}
BAD = {"buckling_tower_heavy": mast(required=F(7, 10))}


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
