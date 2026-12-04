#!/usr/bin/env python3
"""Does an electric car reach 300 km for every battery and consumption? All data are invented.

Usage:
    python3 robust_ev_range.py            # build, check, print a summary
    python3 robust_ev_range.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

E, U, C = inp(0), inp(1), inp(2)


def car(c_high=F(19, 100)):
    """Battery (kWh), usable share and consumption (kWh/km) as ranges."""
    return robust_certificate(formula=E * U / C, inputs=[("battery", 70, 75), ("usable", F(9, 10), F(95, 100)),
                                                         ("consumption", F(16, 100), c_high)], low=300)


GOOD = {"robust_ev_range": car()}
BAD = {"robust_ev_range_winter": car(c_high=F(23, 100))}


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
