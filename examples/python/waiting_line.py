#!/usr/bin/env python3
"""Waiting line with few places. All data are invented.

Usage:
    python3 waiting_line.py            # build, check, print a summary
    python3 waiting_line.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, queue_certificate

def queue(arrive=8, serve=10, places=10, lost=F(3, 100)):
    """Customers per hour."""
    return queue_certificate(arrive=arrive, serve=serve, places=places, lost=lost)


GOOD = {"queue": queue()}
BAD = {"queue_small": queue(places=5), "queue_busy": queue(arrive=12),
       "queue_strict": queue(lost=F(1, 100)), "queue_closed": queue(serve=0)}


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
