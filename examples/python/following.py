#!/usr/bin/env python3
"""Is the gap to the car in front enough? All data are invented.

Usage:
    python3 following.py            # build, check, print a summary
    python3 following.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, following_certificate

def road(gap=40, follower=8):
    """90 km/h, 1.5 s reaction, the car in front brakes at 8 m/s² (invented)."""
    return following_certificate(speed=25, reaction=F(3, 2), leader_braking=8,
                                 follower_braking=follower, gap=gap)


GOOD = {"following": road()}
BAD = {"following_close": road(gap=30), "following_brakes": road(follower=6)}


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
