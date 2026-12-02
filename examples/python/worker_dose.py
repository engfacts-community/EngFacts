#!/usr/bin/env python3
"""Certify the doses of a worker against the regulation of a country.

Here France: Code du travail, R. 4451-6 to R. 4451-8; doses in mSv per month, all invented.

* a steady record passes both readings of "twelve consecutive months";
* a record with exactly 20 mSv in twelve months passes for calendar months,
  but the checker cannot accept it for periods that start on any day;
* too much dose, a young worker over 6 mSv, and an unborn child at exactly
  1 mSv (the limit is strict) are rejected;
* so are an unknown country code and a country with no transcribed law.

Usage:
    python3 worker_dose.py            # build, check, print a summary
    python3 worker_dose.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, FR_CODE_TRAVAIL_V1, check, worker_dose_certificate


def record(whole_body, months=24, regulation=FR_CODE_TRAVAIL_V1, **options):
    """Constant monthly doses; skin, extremities and lens are kept low."""
    country, law = regulation
    return worker_dose_certificate([whole_body] * months, [5] * months, [8] * months,
                                   [F(1, 2)] * months, country=country, law=law,
                                   **options)


def main() -> int:
    good = {
        "adult": record(F(3, 2), reading="any-day"),
        "adult_limit_calendar": record(F(20, 12), reading="calendar-months"),
        "young": record(F(2, 5), reading="any-day", group="young"),
        "pregnancy": record(F(1, 10), reading="any-day", unborn=F(1, 2)),
    }
    bad = {
        "adult_limit_any_day": record(F(20, 12), reading="any-day"),
        "adult_too_high": record(F(2), reading="calendar-months"),
        "young_too_high": record(F(3, 2), reading="calendar-months", group="young"),
        "unborn_at_limit": record(F(1, 10), reading="any-day", unborn=1),
        "unknown_law": record(F(1, 10), reading="any-day", regulation=("FR", "code-travail-dose-v0")),
        "unknown_country": record(F(1, 10), reading="any-day", regulation=("XX", "any")),
        "country_without_law": record(F(1, 10), reading="any-day",
                                      regulation=("IT", "code-travail-dose-v1")),
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:36s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_dose_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
