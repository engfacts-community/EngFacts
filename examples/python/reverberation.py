#!/usr/bin/env python3
"""Does the echo of a classroom die away fast enough? All data are invented.

Usage:
    python3 reverberation.py            # build, check, print a summary
    python3 reverberation.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, reverberation_certificate

def room(ceiling=F(7, 10)):
    """200 m³; floor 70 m², ceiling 70 m², walls 120 m² (invented coefficients)."""
    return reverberation_certificate(volume=200, coefficient=[F(1, 10), ceiling, F(5, 100)],
                                     area=[70, 70, 120], max_time=F(6, 10))


GOOD = {"reverberation": room()}
BAD = {"reverberation_hard": room(ceiling=F(1, 10)), "reverberation_range": room(ceiling=2)}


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
