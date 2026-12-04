#!/usr/bin/env python3
"""Is a small aircraft loaded within its limits? All data are invented.

Usage:
    python3 weight_balance.py            # build, check, print a summary
    python3 weight_balance.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, weight_balance_certificate

def load(baggage=30, aft=F(24, 10)):
    """Empty aircraft, two people, fuel, baggage (invented values and limits)."""
    return weight_balance_certificate(mass=[600, 160, 100, baggage],
                                      arm=[F(22, 10), 2, F(24, 10), F(32, 10)],
                                      forward=F(21, 10), aft=aft, max_mass=1000)


GOOD = {"weight_balance": load()}
BAD = {"weight_balance_heavy": load(baggage=150), "weight_balance_aft": load(aft=F(221, 100))}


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
