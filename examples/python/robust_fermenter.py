#!/usr/bin/env python3
"""Does a fermenter supply enough oxygen for every transfer rate? All data are invented.

Usage:
    python3 robust_fermenter.py            # build, check, print a summary
    python3 robust_fermenter.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

KLA, CSAT, C = inp(0), inp(1), inp(2)


def fermenter(kla_low=F(5, 100)):
    """Transfer rate kLa (1/s), saturation and set point (g/m³); cells need 0.2 g/m³/s (invented)."""
    return robust_certificate(formula=KLA * (CSAT - C), inputs=[("kLa", kla_low, F(6, 100)),
                                                                ("saturation", 7, F(75, 10)),
                                                                ("set point", F(18, 10), F(22, 10))],
                              low=F(2, 10))


GOOD = {"robust_fermenter": fermenter()}
BAD = {"robust_fermenter_foam": fermenter(kla_low=F(3, 100))}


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
