#!/usr/bin/env python3
"""Does a film reach its thickness for every growth per cycle in its range? All data are invented.

Usage:
    python3 robust_ald.py            # build, check, print a summary
    python3 robust_ald.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

G = inp(0)


def film(cycles=120):
    """Growth 0.095 to 0.105 nm per cycle, target 11 nm (invented values)."""
    return robust_certificate(formula=cycles * G, inputs=[("growth", F(95, 1000), F(105, 1000))], low=11)


GOOD = {"robust_ald": film()}
BAD = {"robust_ald_short": film(cycles=110)}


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
