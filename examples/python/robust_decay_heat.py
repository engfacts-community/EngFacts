#!/usr/bin/env python3
"""Can the cooling remove the decay heat one hour after shutdown? All data are invented.

Usage:
    python3 robust_decay_heat.py            # build, check, print a summary
    python3 robust_decay_heat.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

P0, T, TOP = inp(0), inp(1), inp(2)
POW = lambda x: exp(-F(2, 10) * log(x))  # x to the power -0.2
HEAT = F(622, 10000) * P0 * (POW(T) - POW(T + TOP))  # Way–Wigner approximation (1948)


def plant(capacity=35):
    """Power before shutdown (MW), time since shutdown and time in operation (s); cooling in MW."""
    return robust_certificate(formula=HEAT, inputs=[("power", 3000, 3000), ("since", 3600, 3700),
                                                    ("operated", 31000000, 32000000)], high=capacity)


GOOD = {"robust_decay_heat": plant()}
BAD = {"robust_decay_heat_small_pump": plant(capacity=25)}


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
