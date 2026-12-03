#!/usr/bin/env python3
"""Distillation column for two liquids. All data are invented.

Usage:
    python3 column.py            # build, check, print a summary
    python3 column.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, column_certificate

def column(reflux=2, above=5, stages=11, top=F(95, 100)):
    """Half of each in the feed, half of the feed leaves at the top."""
    return column_certificate(volatility=F(5, 2), reflux=reflux, feed=F(1, 2), top=top,
                              share=F(1, 2), above=above, stages=stages)


GOOD = {"column": column()}
BAD = {"column_short": column(stages=8), "column_reflux": column(reflux=F(1, 2)),
       "column_pure": column(top=1), "column_feed": column(above=12),
       "column_feed_low": column(above=9, stages=13)}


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
