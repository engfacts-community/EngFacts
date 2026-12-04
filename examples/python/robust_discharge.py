#!/usr/bin/env python3
"""Does a river stay below its limit downstream of a discharge for every flow? All data are invented.

Usage:
    python3 robust_discharge.py            # build, check, print a summary
    python3 robust_discharge.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

CB, W, Q = inp(0), inp(1), inp(2)


def river(q_low=20):
    """Background (g/m³), load (g/s) and river flow (m³/s) as ranges; limit 4 g/m³ (invented)."""
    return robust_certificate(formula=CB + W / Q, inputs=[("background", F(5, 10), F(8, 10)), ("load", 40, 50),
                                                          ("flow", q_low, 25)], high=4)


GOOD = {"robust_discharge": river()}
BAD = {"robust_discharge_drought": river(q_low=10)}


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
