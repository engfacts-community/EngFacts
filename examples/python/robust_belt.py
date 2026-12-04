#!/usr/bin/env python3
"""Does a conveyor carry enough for every load area and speed? All data are invented.

Usage:
    python3 robust_belt.py            # build, check, print a summary
    python3 robust_belt.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

A, V, RHO = inp(0), inp(1), inp(2)


def belt(v_low=2):
    """Load cross-section (m²), speed (m/s), bulk density (t/m³); at least 400 t/h."""
    return robust_certificate(formula=3600 * A * V * RHO, inputs=[("area", F(4, 100), F(45, 1000)),
                                                                  ("speed", v_low, F(21, 10)),
                                                                  ("density", F(14, 10), F(15, 10))], low=400)


GOOD = {"robust_belt": belt()}
BAD = {"robust_belt_slow": belt(v_low=F(18, 10))}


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
