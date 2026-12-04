#!/usr/bin/env python3
"""Turbine with wet steam at the outlet: does the power match? All data are invented.

Usage:
    python3 wet_turbine.py            # build, check, print a summary
    python3 wet_turbine.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, wet_turbine_certificate

def lp(power="353728", x="0.8"):
    """500 kg/s from 6.9 MPa, 290 °C (typical of a pressurised water reactor) down to a condenser
    at 40 °C, 80 % steam (invented). The power comes from another program."""
    return wet_turbine_certificate(in_pressure=F("6.9"), in_temperature=F("563.15"),
                                   out_temperature=F("313.15"), out_dryness=F(x), flow=500,
                                   power=F(power), tolerance=F(1, 1000))


GOOD = {"wet_turbine": lp()}
BAD = {"wet_turbine_power": lp(power="400000"), "wet_turbine_dry": lp(x="1"),
       "wet_turbine_impossible": lp(power="594328", x="0.6")}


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
