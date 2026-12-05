#!/usr/bin/env python3
"""How much does light bend when it passes from water into glass? All data are invented.

Usage:
    python3 robust_refraction.py            # build, check, print a summary
    python3 robust_refraction.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, PI, asin, inp, robust_certificate, sin

N2, TH = inp(0), inp(1)
N1 = F(133, 100)  # refractive index of water (invented round value)
# Snell's law: n1 sin(angle in) = n2 sin(angle out); angle out in degrees
OUT = asin(N1 / N2 * sin(TH * PI / 180)) * 180 / PI
INPUTS = [("glass index", F(150, 100), F(152, 100)), ("angle in deg", 30, 40)]


GOOD = {"robust_refraction": robust_certificate(formula=OUT, inputs=INPUTS, high=36)}
BAD = {"robust_refraction_tight": robust_certificate(formula=OUT, inputs=INPUTS, high=33)}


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
