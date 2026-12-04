#!/usr/bin/env python3
"""Does a car stop in time for every speed, reaction and grip in their ranges? All data are invented.

Usage:
    python3 robust_braking.py            # build, check, print a summary
    python3 robust_braking.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

V, T, MU, G = inp(0), inp(1), inp(2), inp(3)
DIST = V * T + V ** 2 / (2 * MU * G)  # reaction distance plus braking distance (m)


def road(mu_low=F(6, 10)):
    """Speed 90 to 100 km/h, reaction 1 to 1.5 s, grip and gravity as ranges (invented)."""
    return robust_certificate(formula=DIST, inputs=[("speed", 25, F(278, 10)), ("reaction", 1, F(15, 10)),
                                                    ("grip", mu_low, F(8, 10)),
                                                    ("gravity", F(980, 100), F(982, 100))], high=110)


GOOD = {"robust_braking": road()}
BAD = {"robust_braking_wet": road(mu_low=F(4, 10))}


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
