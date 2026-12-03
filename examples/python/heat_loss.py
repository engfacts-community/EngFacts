#!/usr/bin/env python3
"""Heating of a small building. All data are invented.

Usage:
    python3 heat_loss.py            # build, check, print a summary
    python3 heat_loss.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, heat_loss_certificate

def house(insulation=F(1, 5), heating=5000, cold=-10, dew=12):
    """Walls, roof and windows (W, m, degrees C)."""
    wall = (100, F(13, 100), F(1, 25), [(F(1, 5), 1), (insulation, F(1, 25))])
    roof = (80, F(1, 10), F(1, 25), [(F(3, 10), F(1, 25))])
    window = (15, F(13, 100), F(1, 25), [(F(1, 50), F(1, 25))])
    return heat_loss_certificate([wall, roof, window], room=20, cold=cold, extra=60,
                                 heating=heating, dew=dew)


GOOD = {"heat_loss": house()}
BAD = {
    "heat_loss_heating": house(heating=3000),
    "heat_loss_insulation": house(insulation=0),
    "heat_loss_cold": house(cold=-40),
    "heat_loss_damp": house(dew=16),
}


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
