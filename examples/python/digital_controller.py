#!/usr/bin/env python3
"""Certify a digital controller as implemented: one-sample delay and quantisation.

Plant: a double integrator (position, velocity) sampled with period
``h = 0.1``, ``x[k+1] = A x[k] + B u[k]``. The state feedback ``u = −K x`` is
computed by a control task that finishes within one sampling period, so its
output is applied at the next sample: ``x[k+1] = A x[k] − B K x[k−1]``.
That the task does finish in time is a timing guarantee (worst-case
execution and response time of the code), which EngFacts takes as an
assumption; see DISCLAIMER.md.

With the augmented state ``z = (x[k], x[k−1])`` the loop is linear,
``z[k+1] = [[A, −BK], [I, 0]] z[k]`` (``EngFacts.StateSpace.delayedLoop``), and a
``dlti-lyapunov`` certificate for it proves stability of the delayed loop.
The actuator command is quantised with step ``q``, an error ``|e| ≤ q/2``
that enters as the disturbance ``w = B e``; the certificate's ``disturbance``
field then makes the checker prove an explicit ultimate bound on every
state component (input-to-state stability).

Cases:
* ``moderate``: stable with the delay; certified, with the quantisation bound;
* ``aggressive``: stable in the ideal loop (spectral radius 0.5) but unstable
  once the delay is taken into account: no certificate exists.

Usage:
    python3 digital_controller.py            # build, check, print a summary
    python3 digital_controller.py --write    # also refresh examples/certificates/
"""

from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

import _engfacts_path  # noqa: F401  (repository copy of the library)
from engfacts_cert import (ENGFACTS_HOME, check, dlyap_exact, lyapunov_certificate,
                           ultimate_bound)

H = F(1, 10)
A = [[F(1), H], [F(0), F(1)]]
B = [H * H / 2, H]
Q_STEP = F(1, 100)  # actuator quantisation step


def ideal_loop(K):
    """``A − B K`` (no delay)."""
    return [[A[i][j] - B[i] * K[j] for j in range(2)] for i in range(2)]


def delayed_loop(K):
    """``[[A, −B K], [I, 0]]``, the loop with a one-sample delay."""
    return [A[0] + [-B[0] * K[0], -B[0] * K[1]],
            A[1] + [-B[1] * K[0], -B[1] * K[1]],
            [F(1), F(0), F(0), F(0)],
            [F(0), F(1), F(0), F(0)]]


def _matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))]


def spectral_radius(M, k: int = 512) -> float:
    """Gelfand's formula ``‖Mᵏ‖^(1/k)`` in floating point (display only)."""
    X = [[float(v) for v in row] for row in M]
    P, scale = [[float(i == j) for j in range(len(X))] for i in range(len(X))], 0.0
    import math
    for _ in range(k):
        P = _matmul(P, X)
        m = max(abs(v) for row in P for v in row) or 1.0
        P = [[v / m for v in row] for row in P]
        scale += math.log(m)
    return math.exp(scale / k)


def extreme_eigenvalues(P, iters: int = 2000) -> tuple[float, float]:
    """Smallest and largest eigenvalues of a symmetric positive definite matrix
    (power iteration in floating point; only used to choose ``ε`` and ``ρ``)."""
    X = [[float(v) for v in row] for row in P]
    n = len(X)

    def top(Y):
        v, lam = [1.0 + 0.1 * i for i in range(n)], 0.0
        for _ in range(iters):
            w = [sum(Y[i][j] * v[j] for j in range(n)) for i in range(n)]
            lam = max(abs(t) for t in w)
            v = [t / lam for t in w]
        return lam

    hi = top(X)
    lo = hi - top([[hi * (i == j) - X[i][j] for j in range(n)] for i in range(n)])
    return lo, hi


def certificate(K):
    """Lyapunov certificate of the delayed loop with the quantisation disturbance.

    ``ε`` and ``ρ`` are taken just inside the extreme eigenvalues of ``P``
    (floating point, then rationalised: the checker re-verifies everything
    exactly), and ``η`` is the best of a few candidates."""
    M = delayed_loop(K)
    P = dlyap_exact(M)  # exact; not positive definite if the loop is unstable
    lo, hi = extreme_eigenvalues(P)
    if lo <= 0:
        raise ValueError("P is not positive definite: the delayed loop is not stable")
    eps = F(lo * 0.999).limit_denominator(1000)
    rho = 1 - F(1 / (hi * 1.001)).limit_denominator(10**6)
    delta = [B[0] * Q_STEP / 2, B[1] * Q_STEP / 2, F(0), F(0)]
    best = None
    for eta in [F(1, 2**k) for k in range(1, 10)]:
        if (1 + eta) * rho >= 1:
            continue
        c = lyapunov_certificate(M, P=P, eps=eps, rho=rho, disturbance=delta, eta=eta)
        if best is None or ultimate_bound(c) < ultimate_bound(best):
            best = c
    return best


def simulate(K, steps=2000, seed=1) -> float:
    """Largest |x_i| after the transient, from rest, under random quantisation errors."""
    rnd = random.Random(seed)
    x, xprev, worst = [0.0, 0.0], [0.0, 0.0], 0.0
    for k in range(steps):
        u = -(float(K[0]) * xprev[0] + float(K[1]) * xprev[1])
        u += rnd.uniform(-float(Q_STEP) / 2, float(Q_STEP) / 2)
        xnew = [x[0] + float(H) * x[1] + float(B[0]) * u, x[1] + float(B[1]) * u]
        xprev, x = x, xnew
        if k > steps // 2:
            worst = max(worst, abs(x[0]), abs(x[1]))
    return worst


CASES = {"moderate": (F(10), F(5)), "aggressive": (F(50), F(10))}


def main() -> int:
    write = "--write" in sys.argv
    certs, ok = {}, True
    for name, K in CASES.items():
        ri, rd = spectral_radius(ideal_loop(K)), spectral_radius(delayed_loop(K))
        print(f"{name}: K = {K[0]}, {K[1]}; spectral radius ideal {ri:.2f}, with delay {rd:.2f}")
        try:
            c = certificate(K)
        except ValueError as e:
            print(f"  no certificate for the delayed loop ({e})")
            ok &= rd >= 1
            continue
        certs[name] = c
        ub = ultimate_bound(c)
        print(f"  certificate: |x_i| ≤ {float(ub) ** 0.5:.4f} eventually (quantisation step "
              f"{Q_STEP}); simulated: {simulate(K):.4f}")
    results = check(list(certs.values()))
    for (name, c), r in zip(certs.items(), results):
        print(f"  Lean: {name}: {'OK' if r.ok else 'FAIL'} {r.verdict or r.error}; "
              f"proved x_i^2 ≤ {float(F(r.ultimate_bound)):.6f} eventually")
        ok &= r.ok and F(r.ultimate_bound) == ultimate_bound(c)
    if write:
        out = ENGFACTS_HOME / "examples" / "certificates"
        c = certs["moderate"]
        (out / "valid_lyapunov_delayed_quantised.json").write_text(json.dumps(c) + "\n")
        bad = json.loads(json.dumps(c))
        bad["disturbance"]["eta"] = {"num": 1, "den": 1}  # (1 + eta) rho ≥ 1
        (out / "invalid_lyapunov_delayed_eta.json").write_text(json.dumps(bad) + "\n")
        print(f"wrote certificates to {out}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
