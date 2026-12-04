#!/usr/bin/env python3
"""Does a classroom stay below 1000 ppm of CO₂ for every air flow? All data are invented.

Usage:
    python3 robust_co2.py            # build, check, print a summary
    python3 robust_co2.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

CO, G, Q = inp(0), inp(1), inp(2)


def room(q_low=F(35, 100)):
    """Outdoor CO₂ (ppm), CO₂ from 30 people (m³/s), fresh air (m³/s)."""
    return robust_certificate(formula=CO + G / Q * 10**6, inputs=[("outdoor", 400, 420),
                                                                  ("people", F(15, 100000), F(156, 1000000)),
                                                                  ("air", q_low, F(4, 10))], high=1000)


GOOD = {"robust_co2": room()}
BAD = {"robust_co2_closed": room(q_low=F(2, 10))}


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
