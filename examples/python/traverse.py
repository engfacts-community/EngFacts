#!/usr/bin/env python3
"""Is a traverse corrected by the Bowditch rule? All data are invented.

Usage:
    python3 traverse.py            # build, check, print a summary
    python3 traverse.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, traverse_certificate

D = [F(100), F(50), F(-80), F(-698, 10)]  # eastings of four legs, m (invented)
L = [F(100), F(60), F(90), F(70)]  # lengths of the legs, m


def bowditch(d, l):
    """Each leg takes a share of the misclosure in proportion to its length."""
    e, s = sum(d), sum(l)
    return [di - e * li / s for di, li in zip(d, l)]


GOOD = {"traverse": traverse_certificate(legs=D, lengths=L, corrected=bowditch(D, L))}
BAD = {"traverse_open": traverse_certificate(legs=D, lengths=L, corrected=D)}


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
