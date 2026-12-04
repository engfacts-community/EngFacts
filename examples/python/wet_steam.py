#!/usr/bin/env python3
"""Wet steam in a condenser: is the enthalpy right? All data are invented.

Usage:
    python3 wet_steam.py            # build, check, print a summary
    python3 wet_steam.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, wet_steam_certificate

def mix(h="2092.342", T="313.15", x="0.8"):
    """Wet steam at 40 °C, 80 % steam by mass. The enthalpy comes from another program."""
    return wet_steam_certificate(temperature=F(T), dryness=F(x), enthalpy=F(h),
                                 tolerance=F(1, 100))


GOOD = {"wet_steam": mix(), "wet_steam_water": mix(h="167.541", x="0")}
BAD = {"wet_steam_wrong": mix(h="2100"), "wet_steam_dryness": mix(x="1.2"),
       "wet_steam_hot": mix(T="650")}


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
