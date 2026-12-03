#!/usr/bin/env python3
"""Chance of an accident with several causes. All data are invented.

Usage:
    python3 risk.py            # build, check, print a summary
    python3 risk.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, risk_certificate

def study(pump=F(1, 100), limit=F(3, 10000), causes=((0, 1), (2,))):
    """Two pumps, and a fire that stops both."""
    return risk_certificate([pump, pump, F(1, 10000)], causes, limit=limit)


GOOD = {"risk": study()}
BAD = {"risk_pumps": study(pump=F(1, 50)), "risk_single": study(causes=((0,), (1,), (2,))),
       "risk_limit": study(limit=F(1, 10000)), "risk_chance": study(pump=2),
       "risk_part": study(causes=((0, 7),))}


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
