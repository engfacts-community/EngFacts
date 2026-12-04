#!/usr/bin/env python3
"""Screening soil eaten by a child (hazard index). All data are invented.

Usage:
    python3 hazard.py            # build, check, print a summary
    python3 hazard.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, hazard_certificate

def site(second=5):
    """Two chemicals in soil; all values invented, not taken from any agency."""
    return hazard_certificate(conc=[100, second], rfd=[F(3, 1000), F(3, 10000)],
                              intake=F(2, 10000), frequency=350, duration=6, body_weight=15,
                              averaging=6 * 365)


GOOD = {"hazard": site()}
BAD = {"hazard_high": site(second=20)}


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
