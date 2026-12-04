#!/usr/bin/env python3
"""Is a surveyed parcel area within its tolerance for every measuring error? All data are invented.

Usage:
    python3 robust_parcel.py            # build, check, print a summary
    python3 robust_parcel.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

A, B = inp(0), inp(1)


def parcel(err=F(2, 100)):
    """Sides 100 m and 50 m measured within ±err; the area must be 5000 ± 3 m²."""
    return robust_certificate(formula=A * B, inputs=[("side a", 100 - err, 100 + err),
                                                     ("side b", 50 - err / 2, 50 + err / 2)],
                              low=4997, high=5003)


GOOD = {"robust_parcel": parcel()}
BAD = {"robust_parcel_tape": parcel(err=F(1, 10))}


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
