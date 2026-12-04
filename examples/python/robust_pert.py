#!/usr/bin/env python3
"""Does a task finish before its deadline for every estimate in range? All data are invented.

Usage:
    python3 robust_pert.py            # build, check, print a summary
    python3 robust_pert.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

O, M, P = inp(0), inp(1), inp(2)


def task(p_high=40):
    """Three-point estimate (days): optimistic, most likely, pessimistic; deadline 28 days."""
    return robust_certificate(formula=(O + 4 * M + P) / 6, inputs=[("optimistic", 18, 20), ("likely", 24, 26),
                                                                   ("pessimistic", 36, p_high)], high=28)


GOOD = {"robust_pert": task()}
BAD = {"robust_pert_risky": task(p_high=60)}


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
