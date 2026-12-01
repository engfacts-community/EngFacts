#!/usr/bin/env python3
"""Certify vibration amplitudes of a machine on an elastic foundation.

The foundation block (8 t, springs 5 × 10⁷ N/m to the ground) carries a
machine (2 t, mounts 2 × 10⁶ N/m) with a rotating unbalance of 1 kN.
Damping is stiffness-proportional, ``C = β K`` with ``β = 1/1500`` s
(about 1 % of critical at the first natural frequency, 4.92 Hz:
``ζ = β ω₁ / 2``).

``forced_vibration_certificate`` solves the steady-state equations
**exactly** (rational amplitudes ``a``, ``b`` with
``x(t) = a cos Ωt + b sin Ωt``); Lean proves that ``x`` solves the equation of
motion at every time and that every displacement stays within 0.1 mm.

* 1500 rpm (Ω ≈ 157.08 rad/s, far above both natural frequencies): certified.
* 300 rpm (Ω ≈ 31.42 rad/s, close to the first natural frequency): the
  amplitude exceeds the limit, so no certificate is produced.

Ω is taken as a rational approximation of 2π·rpm/60; the certificate states
the exact Ω it uses.

Usage:
    python3 forced_vibration.py            # build, check, print a summary
    python3 forced_vibration.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, check, forced_response, forced_vibration_certificate
from vibration import shear_frame

M, K = shear_frame([F(8000), F(2000)], [F(50_000_000), F(2_000_000)])
BETA = F(1, 1500)
C = [[BETA * k for k in row] for row in K]
LOAD = [F(0), F(1000)]                 # unbalance force on the machine [N]
LIMIT = [F(1, 10000)] * 2              # 0.1 mm on both degrees of freedom


def main() -> int:
    certs, bad = {}, {}
    for name, omega in {"machine_1500rpm": F(15708, 100), "machine_300rpm": F(3142, 100)}.items():
        a, b = forced_response(M, C, K, LOAD, omega)
        amp = [float(ai * ai + bi * bi) ** 0.5 * 1000 for ai, bi in zip(a, b)]
        print(f"{name:16s} Ω = {float(omega):7.2f} rad/s, amplitudes "
              + ", ".join(f"{x:.4f} mm" for x in amp))
        try:
            certs[name] = forced_vibration_certificate(M, C, K, LOAD, omega, LIMIT)
        except ValueError as e:
            print(f"{'':16s} no certificate: {e}")
    c = copy.deepcopy(certs["machine_1500rpm"])
    c["amplitudeLimits"] = [{"num": 1, "den": 10**6}] * 2   # 1 µm: too strict
    bad["limit_too_strict"] = c
    c = copy.deepcopy(certs["machine_1500rpm"])
    c["omega"] = {"num": 3142, "den": 100}                  # amplitudes of another speed
    bad["wrong_speed"] = c
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    print()
    ok_all = "machine_300rpm" not in certs
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        print(f"{name:32s} {res.verdict if res.ok else 'REJECTED: ' + str(res.error)}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_forced_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_forced_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
