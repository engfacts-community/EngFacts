#!/usr/bin/env python3
"""Does a shaft stay below yield for every bending and torsion stress? All data are invented.

Usage:
    python3 robust_vonmises.py            # build, check, print a summary
    python3 robust_vonmises.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate, sqrt

S, T = inp(0), inp(1)
VM = sqrt(S ** 2 + 3 * T ** 2)  # von Mises stress (MPa)


def shaft(t_high=60):
    """Bending and shear stress (MPa) as ranges; the steel yields at 235 MPa (an input)."""
    return robust_certificate(formula=VM, inputs=[("bending", 120, 150), ("shear", 40, t_high)], high=235)


GOOD = {"robust_vonmises": shaft()}
BAD = {"robust_vonmises_torque": shaft(t_high=120)}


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
