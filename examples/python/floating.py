#!/usr/bin/env python3
"""Stability of a box-shaped barge. All data are invented.

Usage:
    python3 floating.py            # build, check, print a summary
    python3 floating.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, floating_certificate

def barge(mass=400000, centre=2, deck=3, tilt=F(1, 5), margin=1, breadth=10):
    """20 m long (kg, m)."""
    return floating_certificate(length=20, breadth=breadth, deck=deck, mass=mass, centre=centre,
                                water=1000, tilt=tilt, margin=margin)


GOOD = {"floating": barge()}
BAD = {"floating_high_load": barge(centre=5), "floating_narrow": barge(breadth=3),
       "floating_low_deck": barge(deck=F(5, 2)), "floating_tilt": barge(deck=9, tilt=F(1, 2)),
       "floating_margin": barge(margin=4)}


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
