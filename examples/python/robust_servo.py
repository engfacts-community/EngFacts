#!/usr/bin/env python3
"""Does a control loop keep its steady error small for every plant gain? All data are invented.

Usage:
    python3 robust_servo.py            # build, check, print a summary
    python3 robust_servo.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

KP, G = inp(0), inp(1)


def loop(kp_low=8):
    """Proportional gain and plant gain as ranges; the steady error 1 / (1 + Kp G) must be ≤ 6 %."""
    return robust_certificate(formula=1 / (1 + KP * G), inputs=[("Kp", kp_low, 10), ("plant", 2, F(25, 10))],
                              high=F(6, 100))


GOOD = {"robust_servo": loop()}
BAD = {"robust_servo_soft": loop(kp_low=5)}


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
