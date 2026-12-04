#!/usr/bin/env python3
"""Is the ground-level pollution below its limit for every weather? All data are invented.

Usage:
    python3 robust_plume.py            # build, check, print a summary
    python3 robust_plume.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

Q, U, SY, SZ, H, PI = inp(0), inp(1), inp(2), inp(3), inp(4), inp(5)
C = Q / (PI * U * SY * SZ) * exp(-H ** 2 / (2 * SZ ** 2))  # Gaussian plume, ground level (g/m³)


def stack(h=(60, 62)):
    """Emission (g/s), wind (m/s), spreads (m), stack height (m); limit 600 µg/m³ (invented)."""
    return robust_certificate(formula=C, inputs=[("emission", 50, 55), ("wind", 4, 5), ("spread y", 80, 90),
                                                 ("spread z", 40, 45), ("height", *h), ("pi", F(31415, 10000), F(31416, 10000))],
                              high=F(6, 10000))


GOOD = {"robust_plume": stack()}
BAD = {"robust_plume_short_stack": stack(h=(30, 32))}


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
