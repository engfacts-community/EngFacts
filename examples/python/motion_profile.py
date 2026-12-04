#!/usr/bin/env python3
"""Does an axis finish a move in time? All data are invented.

Usage:
    python3 motion_profile.py            # build, check, print a summary
    python3 motion_profile.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, motion_profile_certificate

def move(distance=1, time=3):
    """An axis at 0.5 m/s and 2 m/s² (invented values)."""
    return motion_profile_certificate(distance=distance, speed=F(1, 2), acceleration=2, time=time)


GOOD = {"motion_profile": move()}
BAD = {"motion_profile_late": move(time=2), "motion_profile_short": move(distance=F(1, 10))}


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
