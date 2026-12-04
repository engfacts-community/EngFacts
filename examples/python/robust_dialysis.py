#!/usr/bin/env python3
"""Does a dialysis session reach its dose for every clearance and body water? All data are invented.

Usage:
    python3 robust_dialysis.py            # build, check, print a summary
    python3 robust_dialysis.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

K_, T, V = inp(0), inp(1), inp(2)


def session(k_low=F(22, 100)):
    """Clearance (L/min), time (min), body water (L); the dose Kt/V must reach 1.2 (an input)."""
    return robust_certificate(formula=K_ * T / V, inputs=[("clearance", k_low, F(25, 100)), ("time", 240, 250),
                                                          ("water", 38, 42)], low=F(12, 10))


GOOD = {"robust_dialysis": session()}
BAD = {"robust_dialysis_low_flow": session(k_low=F(18, 100))}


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
