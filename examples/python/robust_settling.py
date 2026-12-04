#!/usr/bin/env python3
"""Does a control loop settle within 2 s for every damping and speed? All data are invented.

Usage:
    python3 robust_settling.py            # build, check, print a summary
    python3 robust_settling.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

Z, W = inp(0), inp(1)


def loop(w_low=4):
    """Damping ratio and natural frequency (rad/s); settling time 4 / (ζ ω) at most 2 s."""
    return robust_certificate(formula=4 / (Z * W), inputs=[("damping", F(6, 10), F(7, 10)), ("frequency", w_low, 5)],
                              high=2)


GOOD = {"robust_settling": loop()}
BAD = {"robust_settling_slow": loop(w_low=3)}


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
