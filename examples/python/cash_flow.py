#!/usr/bin/env python3
"""Certify NPV and IRR claims of retrofit investments.

* A heat-pump retrofit: 12 000 invested, 900 saved every year for 20 years.
  At a 4 % discount rate the NPV is computed **exactly**; the IRR is bracketed
  within 10⁻⁶ by bisection on exact NPV values. The cash flows are
  conventional, so Lean proves the IRR is unique and that every discount rate
  below the bracket gives a positive NPV.
* A PV system with an inverter replacement in year 12 (two sign changes): an
  IRR bracket is still certified, but not its uniqueness.
* A certificate claiming the IRR is above 5 % is rejected.

Usage:
    python3 cash_flow.py            # build, check, print a summary
    python3 cash_flow.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, cash_flow_certificate, check

PROJECTS = {
    "heat_pump": ([-12_000] + [900] * 20, F(1, 25)),
    "pv_inverter": ([-8_000] + [750] * 11 + [750 - 1_500] + [750] * 13, F(3, 100)),
}


def main() -> int:
    certs = {name: cash_flow_certificate(cf, rate) for name, (cf, rate) in PROJECTS.items()}
    bad = {}
    c = copy.deepcopy(certs["heat_pump"])
    c["irrBracket"] = [{"num": 1, "den": 20}, {"num": 1, "den": 10}]    # claims 5 %–10 %
    bad["irr_too_high"] = c
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        if res.ok:
            npv = float(F(res.npv)) if res.npv else None
            print(f"{name:28s} {res.verdict}: NPV = {npv:,.2f}, IRR ∈ {res.irr_bracket}"
                  + (" (unique)" if name == "heat_pump" else ""))
        else:
            print(f"{name:28s} REJECTED: {res.error}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_cashflow_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_cashflow_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
