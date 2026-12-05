#!/usr/bin/env python3
"""Does a heat pump heat a house on a cold day? Its power comes from a chart with two inputs.
All data are invented.

Usage:
    python3 robust_heat_pump.py            # build, check, print a summary
    python3 robust_heat_pump.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate, table2

OUT, FLOW, UA = inp(0), inp(1), inp(2)
# Heating power (kW) of the heat pump, by outdoor temperature (C), one row per water flow
# temperature (C). Invented points; a real check uses the maker's data sheet.
POWER = [
    (35, [(-15, 7), (-7, 9), (2, 11), (7, F(25, 2)), (15, 14)]),
    (45, [(-15, 6), (-7, 8), (2, 10), (7, F(23, 2)), (15, 13)]),
    (55, [(-15, 5), (-7, 7), (2, 9), (7, F(21, 2)), (15, 12)]),
]
INSIDE = 20  # C, the room temperature to keep
# Power left after the heat loss UA (inside - outside), kW (UA in kW/K)
MARGIN = table2(OUT, FLOW, POWER) - UA * (INSIDE - OUT)
INPUTS = [("outdoor temperature C", -7, 2), ("flow temperature C", 35, 45),
          ("heat loss kW/K", F(25, 100), F(28, 100))]


GOOD = {"robust_heat_pump": robust_certificate(formula=MARGIN, inputs=INPUTS, low=0)}
# With radiators that need water at up to 55 C, the pump gives less: refused.
BAD = {"robust_heat_pump_hot_water": robust_certificate(
    formula=MARGIN, inputs=[INPUTS[0], ("flow temperature C", 35, 55), INPUTS[2]], low=0)}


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
