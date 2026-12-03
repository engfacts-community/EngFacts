#!/usr/bin/env python3
"""Fatigue of a metal part. The curve, the tests and the loads are invented.

Usage:
    python3 fatigue.py            # build, check, print a summary
    python3 fatigue.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, fatigue_certificate

# Stress ranges in N/mm²; ratio of the smallest to the largest stress.
TESTS = [{"stress": 60, "ratio": 0}, {"stress": 250, "ratio": F(1, 10)}]


def part(history=((200, 50000), (100, 300000), (80, 400000)), ratio=F(1, 20), limit=1,
         conditions=None):
    return fatigue_certificate(history, constant=2 * 10**12, slope=3, limit=limit, tests=TESTS,
                               conditions={"ratio": ratio} if conditions is None else conditions)


def main() -> int:
    good = {"fatigue": part()}
    bad = {
        "fatigue_damage": part(limit=F(1, 4)),
        "fatigue_high": part(history=[(300, 10)]),
        "fatigue_low": part(history=[(40, 10)]),
        "fatigue_ratio": part(ratio=F(1, 2)),
        "fatigue_missing": part(conditions={}),
        "fatigue_override": part(conditions={"ratio": F(1, 20), "stress": 100}),
        "fatigue_empty": part(history=[]),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:34s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
