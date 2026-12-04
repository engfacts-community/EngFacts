#!/usr/bin/env python3
"""Is a fine-grained steel strong enough for every grain size? All data are invented.

Usage:
    python3 robust_hall_petch.py            # build, check, print a summary
    python3 robust_hall_petch.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

S0, K_, D = inp(0), inp(1), inp(2)


def steel(d=(F(5, 10**6), F(6, 10**6))):
    """Base strength (MPa), Hall–Petch slope (MPa·√m), grain size (m); at least 300 MPa."""
    return robust_certificate(formula=S0 + K_ / sqrt(D), inputs=[("base", 70, 80), ("slope", F(7, 10), F(78, 100)),
                                                                 ("grain", *d)], low=300)


GOOD = {"robust_hall_petch": steel()}
BAD = {"robust_hall_petch_coarse": steel(d=(F(15, 10**6), F(20, 10**6)))}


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
