#!/usr/bin/env python3
"""Does a sprayer stay within the label rate for every flow and speed? All data are invented.

Usage:
    python3 robust_sprayer.py            # build, check, print a summary
    python3 robust_sprayer.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, inp, robust_certificate

Q, V = inp(0), inp(1)


def run(speed_low=F(19, 10)):
    """Flow (m³/s) and speed (m/s) as ranges, 12 m boom, limit 250 L/ha (invented)."""
    return robust_certificate(formula=Q / (V * 12), inputs=[("flow", F(48, 100000), F(52, 100000)),
                                                            ("speed", speed_low, F(21, 10))],
                              high=F(25, 10**6))


GOOD = {"robust_sprayer": run()}
BAD = {"robust_sprayer_slow": run(speed_low=F(16, 10))}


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
