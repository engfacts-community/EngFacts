#!/usr/bin/env python3
"""Does a digester keep the sludge long enough for every inflow? All data are invented.

Usage:
    python3 robust_digester.py            # build, check, print a summary
    python3 robust_digester.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

V, Q = inp(0), inp(1)


def digester(q_high=95):
    """Volume (m³) and inflow (m³/day); the sludge must stay at least 20 days."""
    return robust_certificate(formula=V / Q, inputs=[("volume", 2000, 2000), ("inflow", 80, q_high)], low=20)


GOOD = {"robust_digester": digester()}
BAD = {"robust_digester_overload": digester(q_high=110)}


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
