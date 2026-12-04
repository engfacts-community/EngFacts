#!/usr/bin/env python3
"""Is the noise of a machine low enough at the fence for every source level and distance? All data are invented.

Usage:
    python3 robust_noise.py            # build, check, print a summary
    python3 robust_noise.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate

L0, D = inp(0), inp(1)
LEVEL = L0 - 20 * log(D) / log(10)  # free field, point source (dB)


def site(d_low=50):
    """Level at 1 m (dB) and distance to the fence (m) as ranges; limit 57 dB (an input)."""
    return robust_certificate(formula=LEVEL, inputs=[("source", 88, 90), ("distance", d_low, 60)], high=57)


GOOD = {"robust_noise": site()}
BAD = {"robust_noise_close": site(d_low=30)}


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
