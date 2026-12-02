#!/usr/bin/env python3
"""Certify the multiplication factor of a small reactor model.

A slab, two energy groups, finite-difference diffusion, zero flux outside.
All data are invented. The power iteration runs in floating point and is not
trusted: Lean checks the bracket of k exactly.

* a thin slab is proved subcritical, a thick one supercritical;
* a bracket that is too low, and a wrong importance, are rejected.

Usage:
    python3 k_eff.py            # build, check, print a summary
    python3 k_eff.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, k_eff_certificate

# Invented two-group data (cm): diffusion, absorption, scattering, production.
D = (F(13, 10), F(4, 10))
ABSORPTION = (F(1, 100), F(8, 100))
SCATTERING = F(2, 100)
PRODUCTION = (F(6, 1000), F(125, 1000))


def slab(cells: int, width: F):
    """Loss and production matrices; unknown ``2 c + g`` is group g of cell c."""
    n = 2 * cells
    M = [[F(0)] * n for _ in range(n)]
    P = [[F(0)] * n for _ in range(n)]
    for c in range(cells):
        for g in range(2):
            i = 2 * c + g
            leak = D[g] / width**2
            M[i][i] += 2 * leak + ABSORPTION[g]
            for d in (c - 1, c + 1):
                if 0 <= d < cells:
                    M[i][2 * d + g] -= leak
        M[2 * c][2 * c] += SCATTERING          # leaves the fast group
        M[2 * c + 1][2 * c] -= SCATTERING      # enters the thermal group
        for g in range(2):
            P[2 * c][2 * c + g] += PRODUCTION[g]   # fission neutrons are fast
    return M, P


def main() -> int:
    good = {"thin_slab": k_eff_certificate(*slab(6, F(4))),
            "thick_slab": k_eff_certificate(*slab(8, F(15)))}
    for name, c in good.items():
        lo, hi = (F(c[k]["num"], c[k]["den"]) for k in ("lower", "upper"))
        print(f"{name:12s} {float(lo):.6f} <= k <= {float(hi):.6f}")
    low = copy.deepcopy(good["thick_slab"])
    low["upper"] = {"num": 99, "den": 100}
    wrong = copy.deepcopy(good["thin_slab"])
    wrong["importance"][0]["num"] *= 2
    bad = {"upper_too_low": low, "wrong_importance": wrong}
    results = check(list(good.values()) + list(bad.values()))
    names = list(good) + [f"(should fail) {k}" for k in bad]
    ok_all = True
    for name, res in zip(names, results):
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)[:90]}")
        ok_all &= res.ok != name.startswith("(should fail)")
    verdicts = [r.verdict for r in results[:2]]
    ok_all &= verdicts == ["subcritical", "supercritical"]
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for prefix, certs in (("valid", good), ("invalid", bad)):
            for name, c in certs.items():
                (out / f"{prefix}_keff_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
