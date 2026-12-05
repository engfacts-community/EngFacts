#!/usr/bin/env python3
"""Does a single-phase load draw a real power within its range? All data are invented.

Usage:
    python3 robust_power_factor.py            # build, check, print a summary
    python3 robust_power_factor.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, cos, inp, robust_certificate, sin

V, I, PHI = inp(0), inp(1), inp(2)
POWER = V * I * cos(PHI)  # real power P = V I cos(phi), W
INPUTS = [("voltage V", 225, 235), ("current A", F(95, 10), F(105, 10)),
          ("phase angle rad", F(25, 100), F(45, 100))]


GOOD = {"robust_power_factor": robust_certificate(formula=POWER, inputs=INPUTS, low=1900, high=2400)}
BAD = {"robust_power_factor_low": robust_certificate(formula=POWER, inputs=INPUTS, low=2000)}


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
