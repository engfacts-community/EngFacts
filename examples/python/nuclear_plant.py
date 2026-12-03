#!/usr/bin/env python3
"""Steam generator, containment and nuclear pressure equipment.

All designs are invented. The range of the containment is the one of real tests
(CVTR, IN-1403); the range of the steam generator is invented.

Usage:
    python3 nuclear_plant.py            # build, check, print a summary
    python3 nuclear_plant.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import (ENGFACTS_HOME, check, containment_certificate,
                           main_circuit_certificate, nuclear_steel_certificate,
                           steam_generator_certificate)

KG_PER_LB = F(45359237, 10**8)
CVTR_VOLUME = 226920 * F(3048, 10000) ** 3
CVTR_TESTS = [{"volume": CVTR_VOLUME, "steam": lb * KG_PER_LB} for lb in (16525, 17341, 16376)]
STEAM_CONSTANT = F(4615, 10)

SG_TESTS = [{"flow": 5, "conductance": 10, "hot": 300, "saturation": 260},
            {"flow": 20, "conductance": 50, "hot": 330, "saturation": 290}]


def generator(hot=320, needed=300, conditions=None):
    return steam_generator_certificate(flow=10, conductance=30, hot=hot, saturation=280,
                                       needed=needed, tests=SG_TESTS, conditions=conditions)


def containment(volume=CVTR_VOLUME, steam=7600, design=400000, conditions=None):
    return containment_certificate(
        volume=volume, air_pressure=101325, air_temperature=300, steam_constant=STEAM_CONSTANT,
        steam=steam, temperature=400, design=design, tests=CVTR_TESTS, conditions=conditions)


def steel(impact=50, strength=590, country="FR"):
    return nuclear_steel_certificate(F(22, 100), impact, strength, country=country,
                                     law="arrete-2015-12-30-n1-ferritic-v1")


def circuit(test=120, years=10, reached3=105, tearing2=2):
    return main_circuit_certificate(
        country="FR", law="arrete-1999-11-10-v1", design=100, allowed=100, reached2=100,
        reached3=reached3, reached3_degraded=115, test=test, years=years,
        flaws={"tearing2": tearing2, "tearing3": 2, "unstable2": 2, "unstable3": 2,
               "unstable4": 2})


def main() -> int:
    good = {"steam_generator": generator(), "containment_cvtr": containment(),
            "nuclear_steel_fr": steel(), "main_circuit_fr": circuit()}
    bad = {
        "steam_generator_range": generator(hot=340),
        "steam_generator_heat": generator(needed=301),
        "steam_generator_override": generator(conditions={"hot": 320}),
        "containment_large": containment(volume=10 * CVTR_VOLUME),
        "containment_steam": containment(steam=9000),
        "containment_pressure": containment(design=200000),
        "containment_override": containment(conditions={"steam": 7600}),
        "nuclear_steel_impact": steel(strength=600),
        "nuclear_steel_no_law": steel(country="IT"),
        "main_circuit_test": circuit(test=119),
        "main_circuit_years": circuit(years=11),
        "main_circuit_pressure": circuit(reached3=111),
        "main_circuit_flaws": circuit(tearing2=F(12, 10)),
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
