#!/usr/bin/env python3
"""Does a string of solar modules stay below the inverter limit on a cold day? All data are invented.

Usage:
    python3 pv_string.py            # build, check, print a summary
    python3 pv_string.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, pv_string_certificate

def string(modules=22, tmin=-10):
    """Modules of 40 V at 25 °C, -0.3 %/K; inverter limit 1000 V (invented datasheet values)."""
    return pv_string_certificate(inverter_max=1000, voc=40, beta=F(-3, 1000), tref=25, tmin=tmin,
                                 modules=modules)


GOOD = {"pv_string": string()}
BAD = {"pv_string_long": string(modules=24), "pv_string_cold": string(tmin=-25)}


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
