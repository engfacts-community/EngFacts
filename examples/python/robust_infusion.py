#!/usr/bin/env python3
"""Does a drug infusion stay in the safe window for every patient clearance? All data are invented.

Usage:
    python3 robust_infusion.py            # build, check, print a summary
    python3 robust_infusion.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

RATE, CL = inp(0), inp(1)


def infusion(rate_high=45):
    """Steady concentration = infusion rate / clearance (mg/h, L/h); window 5 to 15 mg/L (invented)."""
    return robust_certificate(formula=RATE / CL, inputs=[("rate", 40, rate_high), ("clearance", 4, 6)],
                              low=5, high=15)


GOOD = {"robust_infusion": infusion()}
BAD = {"robust_infusion_fast": infusion(rate_high=80)}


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
