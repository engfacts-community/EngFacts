#!/usr/bin/env python3
"""Is a car safe from rolling over for every load height? All data are invented.

Usage:
    python3 robust_rollover.py            # build, check, print a summary
    python3 robust_rollover.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

T, H = inp(0), inp(1)


def car(h_high=F(65, 100)):
    """Track width and height of the centre of gravity (m); T / 2h must be at least 1.1 (invented)."""
    return robust_certificate(formula=T / (2 * H), inputs=[("track", F(155, 100), F(158, 100)),
                                                           ("height", F(55, 100), h_high)], low=F(11, 10))


GOOD = {"robust_rollover": car()}
BAD = {"robust_rollover_roof_box": car(h_high=F(75, 100))}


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
