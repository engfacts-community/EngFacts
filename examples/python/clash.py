#!/usr/bin/env python3
"""Is the clash list of a small building model complete? All data are invented.

Usage:
    python3 clash.py            # build, check, print a summary
    python3 clash.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, clash_certificate

DUCT = ((0, 0, 3), (10, F(1, 2), F(7, 2)))  # m
BEAM = ((4, 0, F(13, 4)), (5, 8, 4))
PIPE = ((0, 2, F(7, 2)), (10, F(21, 10), F(18, 5)))
COLUMN = ((9, 1, 0), (F(19, 2), F(3, 2), 4))
BOXES = [DUCT, BEAM, PIPE, COLUMN]


GOOD = {"clash": clash_certificate(BOXES, [(0, 1), (1, 2)])}
BAD = {"clash_missed": clash_certificate(BOXES, [(0, 1)]),
       "clash_false": clash_certificate(BOXES, [(0, 1), (1, 2), (2, 3)])}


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
