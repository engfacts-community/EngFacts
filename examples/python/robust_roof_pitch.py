#!/usr/bin/env python3
"""Is the pitch of a roof within its range for every rise and run? All data are invented.

Usage:
    python3 robust_roof_pitch.py            # build, check, print a summary
    python3 robust_roof_pitch.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, atan, inp, robust_certificate

RISE, RUN = inp(0), inp(1)
PITCH = atan(RISE / RUN) * 180 / PI  # roof pitch, degrees
INPUTS = [("rise m", F(24, 10), F(26, 10)), ("run m", 5, F(51, 10))]


GOOD = {"robust_roof_pitch": robust_certificate(formula=PITCH, inputs=INPUTS, low=20, high=30)}
BAD = {"robust_roof_pitch_steep": robust_certificate(formula=PITCH, inputs=INPUTS, low=26, high=30)}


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
