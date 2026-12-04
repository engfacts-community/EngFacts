#!/usr/bin/env python3
"""Does an LED get the right current for every supply and diode voltage? All data are invented.

Usage:
    python3 robust_led.py            # build, check, print a summary
    python3 robust_led.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

VS, VF, R_ = inp(0), inp(1), inp(2)


def led(r=165):
    """Supply and LED voltage (V), resistor (Ω, ± 1 %); current 15 to 20 mA."""
    return robust_certificate(formula=(VS - VF) / R_, inputs=[("supply", F(49, 10), F(51, 10)),
                                                              ("LED", F(19, 10), F(21, 10)),
                                                              ("resistor", F(r * 99, 100), F(r * 101, 100))],
                              low=F(15, 1000), high=F(20, 1000))


GOOD = {"robust_led": led()}
BAD = {"robust_led_small_resistor": led(r=150)}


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
