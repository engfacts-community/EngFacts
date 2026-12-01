#!/usr/bin/env python3
"""Certify DC power flows and line limits of a transmission grid.

A 5-bus grid (per-unit values, 100 MVA base) with the slack generator at bus
0, a second generator at bus 4 and loads at buses 1, 2 and 3. Line
susceptances are ``b = 1 / x`` for the reactances ``x`` below.
``dc_power_flow_certificate`` solves the DC power flow **exactly** with
fractions; Lean checks Kirchhoff's current law at every bus, the line flow
law ``f = b (θ_u − θ_v)`` and every thermal limit, and proves that the slack
generator balances the system.

Two variants must be rejected: a peak-load case that overloads a line, and
a certificate with a wrong angle.

**N−1 security** (emergency ratings 125 % of normal): the grid as built is not
N−1 secure (the producer reports the first outage that overloads a line),
so no N−1 certificate is produced; with a second circuit on lines 0–1 and 3–4 it is, and Lean checks
the post-contingency power flow of every single line outage.

**Generator outages**: generators at buses 0 (5.3 p.u.) and 4 (4.7 p.u.) with
equal participation factors. With capacities of 8 p.u. the grid lacks reserve
(losing one generator requires 10 p.u. from the other); with capacities of 10
and 11 p.u. every single generator outage is survived, and Lean checks the
redispatched power flow, every line and every remaining generator.

Usage:
    python3 dc_power_flow.py            # build, check, print a summary
    python3 dc_power_flow.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import copy
import json
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import ENGFACTS_HOME, DCGrid, check, dc_power_flow, dc_power_flow_certificate, line_flows

# (from, to, reactance x [p.u.], limit [p.u.])
LINES = [(0, 1, F(281, 10000), F(5)), (0, 3, F(304, 10000), F(4)), (0, 4, F(64, 10000), F(5)),
         (1, 2, F(108, 10000), F(4)), (2, 3, F(297, 10000), F(4)), (3, 4, F(297, 10000), F(4))]


def grid(load_scale: F = F(1)) -> DCGrid:
    lines = [(u, v, 1 / x, f) for u, v, x, f in LINES]
    loads = [F(0), F(3), F(3), F(4), F(0)]
    gen = [F(0), F(0), F(0), F(0), F(47, 10)]   # slack (bus 0) takes the rest
    injections = [gen[i] - load_scale * loads[i] for i in range(5)]
    return DCGrid(5, lines, 0, injections)


def reinforced() -> DCGrid:
    """Second circuits on lines 0–1 and 3–4."""
    g = grid()
    g.lines = g.lines + [g.lines[0], g.lines[5]]
    return g


def main() -> int:
    cases = {"five_bus": grid()}
    peak = grid(F(13, 10))   # 30 % more load
    certs = {k: dc_power_flow_certificate(g) for k, g in cases.items()}
    try:
        dc_power_flow_certificate(grid(), n1=True, emergency_factor=F(5, 4))
        print("five_bus N-1: UNEXPECTED certificate")
        return 1
    except ValueError as e:
        print(f"five_bus N-1: {e}")
    gens_small = [(0, F(53, 10), F(1), F(8)), (4, F(47, 10), F(1), F(8))]
    gens = [(0, F(53, 10), F(1), F(10)), (4, F(47, 10), F(1), F(11))]
    try:
        dc_power_flow_certificate(reinforced(), n1=True, emergency_factor=F(5, 4), generators=gens_small)
        print("small reserve: UNEXPECTED certificate")
        return 1
    except ValueError as e:
        print(f"small reserve: {e}")
    certs["reinforced_n1"] = dc_power_flow_certificate(reinforced(), n1=True, emergency_factor=F(5, 4),
                                                       generators=gens)
    bad = {"overload_peak": dc_power_flow_certificate(peak)}
    c = copy.deepcopy(certs["five_bus"])
    c["angles"][2]["num"] += 1
    bad["wrong_angle"] = c
    c = copy.deepcopy(certs["reinforced_n1"])
    c["contingencies"][3]["angles"] = c["contingencies"][2]["angles"]  # another outage's flow
    bad["n1_wrong_contingency"] = c
    c = copy.deepcopy(certs["reinforced_n1"])
    c["generators"][1]["capacity"] = {"num": 8, "den": 1}   # not enough reserve
    bad["generator_capacity"] = c
    for name, g in {"five_bus": cases["five_bus"], "overload_peak": peak}.items():
        flows = line_flows(g, dc_power_flow(g))
        load = max(abs(f) / l[3] for f, l in zip(flows, g.lines))
        print(f"{name:14s} max line loading {float(load):.0%}, flows "
              + ", ".join(f"{float(f):+.2f}" for f in flows))
    results = check(list(certs.values()) + list(bad.values()))
    names = list(certs) + [f"(should fail) {k}" for k in bad]
    print()
    ok_all = True
    for name, res in zip(names, results):
        expected = not name.startswith("(should fail)")
        status = (f"{res.verdict}, slack injection = {float(F(res.slack_injection)):.3f} p.u."
                  if res.ok else f"REJECTED: {res.error}")
        print(f"{name:30s} {status}")
        ok_all &= res.ok == expected
    if "--write" in sys.argv:
        out = ENGFACTS_HOME / "examples" / "certificates"
        for name, c in certs.items():
            (out / f"valid_dcflow_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        for name, c in bad.items():
            (out / f"invalid_dcflow_{name}.json").write_text(json.dumps(c, indent=1) + "\n")
        print(f"\nwrote certificates to {out.relative_to(ENGFACTS_HOME)}/")
    print("\nall results as expected" if ok_all else "\nUNEXPECTED RESULT")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
