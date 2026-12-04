#!/usr/bin/env python3
"""Can a channel carry the data rate for every noise level? All data are invented.

Usage:
    python3 robust_shannon.py            # build, check, print a summary
    python3 robust_shannon.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, check, exp, inp, log, robust_certificate, sqrt

B, SNR = inp(0), inp(1)
CAP = B * log(1 + SNR) / log(2)  # Shannon capacity (bit/s)


def channel(snr_low=100):
    """Bandwidth (Hz) and signal-to-noise ratio as ranges; needs 120 Mbit/s."""
    return robust_certificate(formula=CAP, inputs=[("bandwidth", 19900000, 20100000), ("SNR", snr_low, 200)],
                              low=120000000)


GOOD = {"robust_shannon": channel()}
BAD = {"robust_shannon_noisy": channel(snr_low=30)}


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
