#!/usr/bin/env python3
"""Water side of a steam generator: does the heat match the steam flow? All data are invented.

Usage:
    python3 boiler.py            # build, check, print a summary
    python3 boiler.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, boiler_certificate

def sg(flow="552.86", heat=1000000, steam_t="563.15", feed_t="503.15"):
    """Feed water at 230 °C, steam at 290 °C, both at 6.9 MPa (invented, typical of a pressurised
    water reactor). The flow comes from another program."""
    return boiler_certificate(feed_pressure=F("6.9"), feed_temperature=F(feed_t),
                              steam_pressure=F("6.9"), steam_temperature=F(steam_t),
                              flow=F(flow), heat=heat, tolerance=F(1, 1000))


GOOD = {"boiler": sg()}
BAD = {"boiler_flow": sg(flow="600"), "boiler_wet": sg(steam_t="550"),
       "boiler_feed": sg(feed_t="573.15")}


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
