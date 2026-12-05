#!/usr/bin/env python3
"""Is a building height measured by angle within its tolerance? All data are invented.

Usage:
    python3 robust_survey_height.py            # build, check, print a summary
    python3 robust_survey_height.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, cos, inp, robust_certificate, sin

DEG = PI / 180  # degrees to radians (the checker bounds pi to 20 decimals)

D, ALPHA, HI = inp(0), inp(1), inp(2)
# Height = distance x tan(angle) + instrument height, m
HEIGHT = D * sin(ALPHA * DEG) / cos(ALPHA * DEG) + HI
INPUTS = [("distance m", F(4998, 100), F(5002, 100)), ("angle deg", F(2999, 100), F(3001, 100)),
          ("instrument height m", F(150, 100), F(152, 100))]


GOOD = {"robust_survey_height": robust_certificate(formula=HEIGHT, inputs=INPUTS, low=F(3030, 100),
                                                   high=F(3045, 100))}
BAD = {"robust_survey_height_tight": robust_certificate(formula=HEIGHT, inputs=INPUTS,
                                                        low=F(3035, 100), high=F(3040, 100))}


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
