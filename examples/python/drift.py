#!/usr/bin/env python3
"""How far a controlled machine can drift from its target. All data are invented.

Usage:
    python3 drift.py            # build, check, print a summary
    python3 drift.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, drift_certificate

def drift(a=F(1, 2), tolerance=F(1, 20), disturbance=F(1, 10), start=F(1, 2), limit=1):
    """Two linked states; the second one is the memory of the controller."""
    return drift_certificate([[a, F(-1, 5)], [F(1, 10), F(1, 2)]], spread=[[tolerance] * 2] * 2,
                             disturbance=[disturbance] * 2, start=[start] * 2, box=[1, 1],
                             limit=[limit] * 2)


GOOD = {"drift": drift()}
BAD = {
    "drift_unstable": drift(a=F(11, 10)),
    "drift_tolerance": drift(tolerance=F(1, 5)),
    "drift_disturbance": drift(disturbance=F(3, 10)),
    "drift_start": drift(start=2),
    "drift_limit": drift(limit=F(1, 2)),
}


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
