#!/usr/bin/env python3
"""Shortest route in a small network. All data are invented.

Usage:
    python3 route.py            # build, check, print a summary
    python3 route.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, route_certificate

LINKS = [(0, 1, 4), (0, 2, 1), (2, 1, 2), (1, 3, 5), (2, 3, 8)]


def wrong_prices():
    c = route_certificate(LINKS, 0, 3)
    c["prices"] = [{"num": x, "den": 1} for x in (0, 4, 1, 9)]
    c["route"] = [0, 1, 3]
    return c


GOOD = {"route": route_certificate(LINKS, 0, 3)}
BAD = {"route_long": route_certificate(LINKS, 0, 3, route=[0, 1, 3]),
       "route_jump": route_certificate(LINKS, 0, 3, route=[0, 3]),
       "route_prices": wrong_prices(), "route_short": route_certificate(LINKS, 0, 3, route=[0])}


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
