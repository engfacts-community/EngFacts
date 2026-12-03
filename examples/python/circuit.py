#!/usr/bin/env python3
"""Electric circuits in direct and alternating current. All circuits are invented.

Usage:
    python3 circuit.py            # build, check, print a summary
    python3 circuit.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from fractions import Fraction as F

import _englib_path  # noqa: F401  (repository copy of the library)
from englib_cert import ENGLIB_HOME, Branch, check, circuit_certificate


def bridge(limit=2):
    """Direct current: a 12 V battery (resistance 1 ohm) and a bridge of five resistors."""
    pairs = [(1, 2, 10), (1, 3, 20), (2, 0, 30), (3, 0, 40), (2, 3, 50)]
    return circuit_certificate([Branch(0, 1, 1, limit, source=(12, 0))] +
                               [Branch(u, v, r, limit) for u, v, r in pairs], [0, 12, 12, 12])


def mains(voltage=330):
    """Alternating current: a source with a cable, feeding a motor and a capacitor."""
    return circuit_certificate(
        [Branch(0, 1, 1, 50, x=1, source=(325, 0)),   # source and cable
         Branch(1, 0, 10, 40, x=8),                   # motor
         Branch(1, 0, 1, 20, x=-20)],                 # capacitor
        [0, voltage])


def changed(cert, path, value):
    """A copy of a certificate with one entry changed."""
    c = deepcopy(cert)
    at = c
    for k in path[:-1]:
        at = at[k]
    at[path[-1]] = value
    return c


def main() -> int:
    good = {"circuit_bridge": bridge(), "circuit_mains": mains()}
    zero, one = {"num": 0, "den": 1}, {"num": 1, "den": 1}
    apart = bridge()
    apart["nodes"].append({"jRe": zero, "jIm": zero, "vRe": zero, "vIm": zero, "limit": one})
    bad = {
        "circuit_current": bridge(limit=F(1, 10)),
        "circuit_voltage": mains(voltage=100),
        "circuit_kirchhoff": changed(bridge(), ("branches", 5, "iRe"), one),
        "circuit_ohm": changed(bridge(), ("branches", 5, "r"), one),
        "circuit_no_resistance": changed(mains(), ("branches", 2, "r"), zero),
        "circuit_ground": changed(bridge(), ("ground",), 1),
        "circuit_apart": apart,
    }
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:40s} {res.verdict if res.ok else 'REFUSED: ' + str(res.error)}")
        ok_all &= res.ok != name.startswith("(should fail)")
    if "--write" in sys.argv:
        out = ENGLIB_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGLIB_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
