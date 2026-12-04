#!/usr/bin/env python3
"""Steam turbine: does the power match the steam flow? All data are invented.

Usage:
    python3 turbine.py            # build, check, print a summary
    python3 turbine.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, turbine_certificate

def hp(power="95641", out_t="623.15", out_p=4):
    """300 kg/s from 16 MPa, 540 °C to 4 MPa, 350 °C (invented). The power comes from another
    program."""
    return turbine_certificate(in_pressure=16, in_temperature=F("813.15"), out_pressure=out_p,
                               out_temperature=F(out_t), flow=300, power=F(power),
                               tolerance=F(1, 1000))


GOOD = {"turbine": hp()}
BAD = {"turbine_power": hp(power="110000"), "turbine_wet": hp(out_t="520"),
       "turbine_up": hp(out_p=20, out_t="900"),
       "turbine_impossible": hp(power="152771", out_t="553.15")}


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
