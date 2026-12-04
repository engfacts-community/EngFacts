#!/usr/bin/env python3
"""Are the cables of a small workshop thick enough? All data are invented.

Usage:
    python3 cables.py            # build, check, print a summary
    python3 cables.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, cables_certificate

COPPER = F(225, 10000)  # Ω mm²/m, copper near 70 °C (a usual design value)


def board(area=(F(3, 2), 4, 10), limit=F(69, 10)):
    """Three circuits at 230 V with a 3 % drop limit (6.9 V); lengths and currents invented."""
    return cables_certificate(resistivity=[COPPER] * 3, length=[20, 35, 40], current=[10, 16, 25],
                              area=list(area), max_drop=[limit] * 3)


GOOD = {"cables": board()}
BAD = {"cables_thin": board(area=(F(3, 2), F(5, 2), 10)),
       "cables_zero": board(area=(F(3, 2), 0, 10))}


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
