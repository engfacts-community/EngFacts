#!/usr/bin/env python3
"""Does a lathe have enough power for every cutting condition? All data are invented.

Usage:
    python3 robust_cutting.py            # build, check, print a summary
    python3 robust_cutting.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

KC, FEED, AP, V = inp(0), inp(1), inp(2), inp(3)


def cut(ap_high=F(21, 10)):
    """Specific force (N/mm²), feed (mm), depth (mm), speed (m/s); spindle 4000 W."""
    return robust_certificate(formula=KC * FEED * AP * V, inputs=[("force", 1800, 2000), ("feed", F(2, 10), F(22, 100)),
                                                                  ("depth", 2, ap_high), ("speed", 3, F(33, 10))],
                              high=4000)


GOOD = {"robust_cutting": cut()}
BAD = {"robust_cutting_deep": cut(ap_high=F(35, 10))}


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
