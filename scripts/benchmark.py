#!/usr/bin/env python3
"""Time certificate checking for growing problem sizes (Markdown output).

Used by the weekly `Benchmarks` GitHub Actions workflow; runnable locally:

    python3 scripts/benchmark.py --max-panels 20 --max-states 6 --max-assembly-panels 160

Each certificate is checked in its own `engfacts-check` call, so every time
includes the start-up of the Lean environment (about 1.4–1.6 s on a
GitHub-hosted runner).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "examples" / "python"))

from engfacts_cert import (assembly_certificate, check, lyapunov_certificate,  # noqa: E402
                           solve_exact, stability_certificate, to_certificate, warren_truss)


def timed(cert: dict) -> tuple[float, bool, str | None]:
    t0 = time.perf_counter()
    (res,) = check([cert], timeout=3600)
    return time.perf_counter() - t0, res.ok, res.verdict


def stable_matrix(n: int, rng: random.Random) -> list[list[Fraction]]:
    """Random rational matrix with absolute row sums < 1 (spectral radius < 1)."""
    A = [[Fraction(rng.randint(-9, 9), 10) for _ in range(n)] for _ in range(n)]
    for row in A:
        s = sum(abs(x) for x in row)
        if s >= 1:
            row[:] = [x * Fraction(9, 10) / s for x in row]
    return A


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-panels", type=int, default=40)
    ap.add_argument("--max-states", type=int, default=8)
    ap.add_argument("--max-assembly-panels", type=int, default=1280)
    args = ap.parse_args()
    ok_all = True

    cpu = "unknown CPU"
    try:
        for line in open("/proc/cpuinfo"):
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    print(f"Machine: {platform.system()} {platform.machine()}, {os.cpu_count()} cores, {cpu}\n")

    print("## Start-up and batching\n")
    print("| what | time (s) |")
    print("|---|---:|")
    tri = ROOT / "examples" / "certificates" / "valid_triangle.json"
    t0 = time.perf_counter()
    check([tri], timeout=3600)
    print(f"| one 3-node certificate (start-up dominated) | {time.perf_counter() - t0:.1f} |")
    batch = []
    for p in range(1, 9):
        t = warren_truss(p)
        q, r = solve_exact(t)
        batch.append(to_certificate(t, q, r))
    t0 = time.perf_counter()
    res = check(batch, timeout=3600)
    ok_all &= all(x.ok for x in res)
    print(f"| eight Warren equilibrium certificates (3–17 nodes) in one call | {time.perf_counter() - t0:.1f} |\n")

    print("## Truss certificates (Warren trusses)\n")
    print("| panels | DOFs | equilibrium (s) | stability, inverse (s) | stability, assembly (s) "
          "| inverse size (kB) | assembly size (kB) | verdict |")
    print("|---:|---:|---:|---:|---:|---:|---:|---|")
    panels = [p for p in (2, 5, 10, 15, 20, 30, 40, 60, 80) if p <= args.max_panels]
    for p in panels:
        t = warren_truss(p)
        q, r = solve_exact(t)
        te, ok_e, _ = timed(to_certificate(t, q, r))
        inv_cert, asm_cert = stability_certificate(t), assembly_certificate(t)
        ts, ok_s, verdict = timed(inv_cert)
        ta, ok_a, verdict_a = timed(asm_cert)
        ok_all &= ok_e and ok_s and ok_a and verdict == verdict_a == "determinate"
        kb = lambda c: len(json.dumps(c)) / 1000
        print(f"| {p} | {t.dim * t.n} | {te:.1f} | {ts:.1f} | {ta:.1f} | {kb(inv_cert):.0f} "
              f"| {kb(asm_cert):.0f} | {verdict} |", flush=True)

    print("\n## Large trusses: assembly certificates only\n")
    print("A right inverse would have (m + r) · d n rationals; the assembly has d per node.\n")
    print("| panels | DOFs | stability, assembly (s) | assembly size (kB) | verdict |")
    print("|---:|---:|---:|---:|---|")
    for p in (q for q in (160, 320, 640, 1280) if q <= args.max_assembly_panels):
        t = warren_truss(p)
        asm_cert = assembly_certificate(t)
        ta, ok_a, verdict_a = timed(asm_cert)
        ok_all &= ok_a and verdict_a == "determinate"
        print(f"| {p} | {t.dim * t.n} | {ta:.1f} | {len(json.dumps(asm_cert)) / 1000:.0f} "
              f"| {verdict_a} |", flush=True)

    print("\n## Lyapunov certificates (random stable rational matrices)\n")
    print("| states | check (s) | certified rho |")
    print("|---:|---:|---|")
    rng = random.Random(2026)
    for n in range(2, args.max_states + 1, 2):
        cert = lyapunov_certificate(stable_matrix(n, rng))
        tl, ok_l, _ = timed(cert)
        ok_all &= ok_l
        rho = Fraction(cert["rho"]["num"], cert["rho"]["den"])
        print(f"| {n} | {tl:.1f} | {float(rho):.4f} |", flush=True)

    print("\nall certificates verified" if ok_all else "\n**UNEXPECTED RESULT**")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
