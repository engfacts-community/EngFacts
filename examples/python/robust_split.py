#!/usr/bin/env python3
"""Does a battery deliver no more power than a load can take, for every resistance? All data are invented.

Usage:
    python3 robust_split.py            # build, check, print a summary
    python3 robust_split.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

V, RS, RL = inp(0), inp(1), inp(2)
P = V ** 2 * RL / (RS + RL) ** 2  # power in the load (W); RL appears twice


def circuit(limit=28, split=None):
    """Battery 12 V ± 0.1 V with internal resistance 0.9 to 1.1 Ω, load 3.5 to 4.5 Ω.
    The true highest power is 26.5 W. The first range (up to 34 W) is too wide because RL appears
    twice; the checker cuts the ranges into pieces until each piece passes."""
    return robust_certificate(formula=P, inputs=[("battery", F(119, 10), F(121, 10)),
                                                 ("internal", F(9, 10), F(11, 10)),
                                                 ("load", F(35, 10), F(45, 10))], high=limit, split=split)


GOOD = {"robust_split": circuit()}
BAD = {"robust_split_no_cut": circuit(split=0), "robust_split_tight": circuit(limit=25)}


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
