#!/usr/bin/env python3
"""Is a two-link column stable under its load? All data are invented.

Usage:
    python3 buckling.py            # build, check, print a summary
    python3 buckling.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, buckling_certificate

# Two rigid links of length 1 m with rotational springs k = 1000 N·m/rad at the base and the joint.
# Energy: ½ k θ1² + ½ k (θ2 − θ1)² − ½ P (θ1² + θ2²); P = 1 N is the reference load.
K = [[2000, -1000], [-1000, 1000]]
KG = [[1, 0], [0, 1]]
TRIAL = [1, F(1618, 1000)]  # close to the buckling shape


GOOD = {"buckling": buckling_certificate(K=K, KG=KG, factor=380, trial=TRIAL, required=300)}
BAD = {"buckling_overload": buckling_certificate(K=K, KG=KG, factor=390, trial=TRIAL)}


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
