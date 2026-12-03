#!/usr/bin/env python3
"""Plan to accept or refuse batches of parts. All data are invented.

Usage:
    python3 sampling.py            # build, check, print a summary
    python3 sampling.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, sampling_certificate

def plan(size=80, allowed=2, good=F(1, 100), refuse=F(1, 20), bad=F(7, 100), miss=F(1, 10)):
    """80 parts are measured; up to 2 bad ones are accepted."""
    return sampling_certificate(size=size, allowed=allowed, good=good, refuse=refuse, bad=bad,
                                miss=miss)


GOOD = {"sampling": plan()}
BAD = {"sampling_small": plan(size=30), "sampling_strict": plan(allowed=0),
       "sampling_loose": plan(allowed=4), "sampling_share": plan(bad=2)}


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
