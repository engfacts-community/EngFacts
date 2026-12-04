#!/usr/bin/env python3
"""Check water and steam values from another program against IAPWS-IF97. All data are invented.

Usage:
    python3 water.py            # build, check, print a summary
    python3 water.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, water_certificate

def state(phase="liquid", p=3, T=300, h="115.331273", v="0.00100215168", tol=F(1, 10**6)):
    """Values as another program would print them (here: test values of the IAPWS release)."""
    return water_certificate(phase, pressure=p, temperature=T, enthalpy=F(h), volume=F(v),
                             tolerance=tol)


GOOD = {"water": state(),
        "water_steam": state("steam", p=30, T=700, h="2631.49474", v="0.00542946619")}
BAD = {"water_wrong": state(h="116.5"),
       "water_boiling": state(p=F(1, 1000)),
       "water_phase": state("steam"),
       "water_hot": state("steam", p=30, T=1200, h="2631.49474", v="0.00542946619")}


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
