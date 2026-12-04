#!/usr/bin/env python3
"""Does an assembly keep its gap for every part within tolerance? All data are invented.

Usage:
    python3 robust_stackup.py            # build, check, print a summary
    python3 robust_stackup.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

H, P1, P2, P3 = inp(0), inp(1), inp(2), inp(3)


def assembly(housing=(F(5000, 100), F(5010, 100))):
    """A housing (mm) holds three parts; the gap must be 0.05 to 0.5 mm."""
    return robust_certificate(formula=H - (P1 + P2 + P3),
                              inputs=[("housing", *housing), ("part 1", F(1995, 100), 20),
                                      ("part 2", F(1495, 100), 15), ("part 3", F(1490, 100), F(1495, 100))],
                              low=F(5, 100), high=F(1, 2))


GOOD = {"robust_stackup": assembly()}
BAD = {"robust_stackup_tight": assembly(housing=(F(4995, 100), F(5005, 100)))}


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
