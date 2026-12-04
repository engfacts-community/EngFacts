#!/usr/bin/env python3
"""Does a mine deliver its contract for every grade and recovery? All data are invented.

Usage:
    python3 robust_ore.py            # build, check, print a summary
    python3 robust_ore.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

T, G, REC = inp(0), inp(1), inp(2)


def mine(grade_low=F(12, 1000)):
    """Ore (t), metal grade and plant recovery as ranges; contract 95 t of metal (invented)."""
    return robust_certificate(formula=T * G * REC, inputs=[("ore", 9800, 10200), ("grade", grade_low, F(14, 1000)),
                                                           ("recovery", F(85, 100), F(90, 100))], low=95)


GOOD = {"robust_ore": mine()}
BAD = {"robust_ore_low_grade": mine(grade_low=F(10, 1000))}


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
