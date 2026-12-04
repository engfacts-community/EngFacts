#!/usr/bin/env python3
"""Is a triangular parcel area within tolerance for every side error? All data are invented.

Usage:
    python3 robust_heron.py            # build, check, print a summary
    python3 robust_heron.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

A, B, C = inp(0), inp(1), inp(2)
S = (A + B + C) / 2
AREA = sqrt(S * (S - A) * (S - B) * (S - C))  # Heron; the sides appear many times


def parcel(err=F(2, 100)):
    """Sides 300, 400, 500 m within ± err; the area must be 60000 ± 30 m²."""
    return robust_certificate(formula=AREA, inputs=[("a", 300 - err, 300 + err), ("b", 400 - err, 400 + err),
                                                    ("c", 500 - err, 500 + err)], low=59970, high=60030)


GOOD = {"robust_heron": parcel()}
BAD = {"robust_heron_rough": parcel(err=F(2, 10))}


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
