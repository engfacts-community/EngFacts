#!/usr/bin/env python3
"""Four bolts under a force away from their centre. All data are invented.

Usage:
    python3 joint_group.py            # build, check, print a summary
    python3 joint_group.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, joint_group_certificate

def joint(fy=-20000, moment=2000000, allowed=200, size=60):
    """Bolts of 157 mm2 at the corners of a square (N, mm)."""
    corners = [(157, 0, 0), (157, size, 0), (157, 0, size), (157, size, size)]
    return joint_group_certificate(corners, fx=0, fy=fy, moment=moment, allowed=allowed)


def not_centred():
    c = joint()
    c["pieces"][0]["x"] = {"num": 0, "den": 1}
    return c


GOOD = {"joint_group": joint()}
BAD = {"joint_group_moment": joint(moment=10000000), "joint_group_small": joint(size=10),
       "joint_group_place": joint(size=0), "joint_group_centre": not_centred()}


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
