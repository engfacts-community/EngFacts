#!/usr/bin/env python3
"""Do bacteria grow faster than they are washed out, for every food level? All data are invented.

Usage:
    python3 robust_monod.py            # build, check, print a summary
    python3 robust_monod.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

MU, S, KS = inp(0), inp(1), inp(2)
GROWTH = MU * S / (KS + S)  # Monod growth rate (1/day); S appears twice


def reactor(s_low=50):
    """Top growth rate, food level (mg/L), half-rate level (mg/L); must beat washout 0.05 per day."""
    return robust_certificate(formula=GROWTH, inputs=[("top rate", F(3, 10), F(35, 100)), ("food", s_low, 80),
                                                      ("half rate", 100, 150)], low=F(5, 100))


GOOD = {"robust_monod": reactor()}
BAD = {"robust_monod_starved": reactor(s_low=10)}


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
