#!/usr/bin/env python3
"""Validated subcriticality, refused outside the validation range; core cooling.

All data are invented. The range is the one of the benchmarks: enrichment
(percent) and moderation (hydrogen to uranium ratio).

* inside the range, with enough uncertainty and margin: accepted;
* outside it, with another program, without parameters, or with less
  uncertainty than the worst bias: refused.

Usage:
    python3 nuclear_validation.py            # build, check, print a summary
    python3 nuclear_validation.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import (ENGFACTS_HOME, check, core_cooling_certificate,
                           k_eff_validation_certificate)

CODE = ("demo-code 1.0", "demo-library 1")
FRENCH_GUIDE = "technical-guidelines-2000-surge-line-v1"
BENCHMARKS = [
    (1, F(1, 1000), F(1002, 1000), {"enrichment": F(2), "moderation": F(2)}),
    (1, F(2, 1000), F(999, 1000), {"enrichment": F(5), "moderation": F(4)}),
    (1, F(1, 1000), F(998, 1000), {"enrichment": F(3), "moderation": F(6)}),
]


def case(enrichment=F(4), moderation=F(3), code=CODE, uncertainty=F(4, 1000), parameters=None):
    if parameters is None:
        parameters = {"enrichment": enrichment, "moderation": moderation}
    return k_eff_validation_certificate(
        CODE, BENCHMARKS, (code, parameters, F(92, 100), uncertainty, F(5, 100)))


def cooling(cladding, country="US", law="10-cfr-50.46-v1"):
    return core_cooling_certificate(cladding, F(1, 10), F(1, 200), country=country, law=law)


def main() -> int:
    good = {"validation_in_range": case(), "cooling_us": cooling(1150),
            "cooling_fr": cooling(1150, "FR", FRENCH_GUIDE)}
    bad = {
        "validation_enrichment": case(enrichment=F(6)),
        "validation_moderation": case(moderation=F(1)),
        "validation_other_code": case(code=("demo-code 2.0", "demo-library 1")),
        "validation_no_parameter": case(parameters={}),
        "validation_missing_parameter": case(parameters={"enrichment": F(4)}),
        "validation_uncertainty": case(uncertainty=F(1, 1000)),
        "cooling_too_hot": cooling(1205),
        "cooling_fr_at_limit": cooling(1200, "FR", FRENCH_GUIDE),
        "cooling_no_law": cooling(1150, country="FR"),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:44s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
