"""Generate EngFacts_truss_certificates.ipynb (run, then execute with nbconvert).

    python make_notebook.py
    jupyter nbconvert --to notebook --execute --inplace EngFacts_truss_certificates.ipynb
"""

import nbformat as nbf

md, code = nbf.v4.new_markdown_cell, nbf.v4.new_code_cell

cells = [
    md("""# EngFacts: checking a floating-point truss solver with Lean

This notebook shows the **certificate workflow** that EngFacts is built for:

1. an ordinary, fast, *untrusted* numerical solver (here `numpy`, in floating point) computes a result;
2. the result is turned into an **exact rational certificate** (JSON);
3. the Lean checker `engfacts-check` verifies it against the formal model in
   `EngFacts.Civil.Truss.Equilibrium`, whose theorems (e.g. global force and moment balance) then apply.

The solver is never trusted. Only the small checker and the Lean kernel's proofs are.

> **Responsible use.** A *verified* certificate means the stated mathematical model
> (pin-jointed truss, force-density equilibrium, the given loads and supports) is
> consistent. It says nothing about whether the model is adequate for a real structure:
> buckling, material strength, connections, dynamic loads, design codes and safety factors
> are outside its scope. See `DISCLAIMER.md`."""),
    code("""import sys, time
from fractions import Fraction
import numpy as np
import matplotlib.pyplot as plt

sys.path.insert(0, "../../python")  # the engfacts_cert package (or pip install ./python)
import engfacts_cert as ef
print("checker available:", (ef.ENGFACTS_HOME / "scripts" / "engfacts-check").exists())"""),
    md("""## 1. The structure

A 6-panel Warren truss of height 7/10, pinned at the left end, vertical roller at the
right end, and a 10 kN downward load at every top node. Coordinates are **exact**
rationals: the height 7/10 has no exact binary floating-point representation, which
will matter below."""),
    code("""truss = ef.warren_truss(panels=6, load=-10, height=Fraction(7, 10))
print(f"{truss.n} nodes, {len(truss.elements)} elements, restrained DOFs: {truss.restrained_dofs()}")

def draw(ax, p, forces=None):
    xy = np.array([[float(c) for c in row] for row in p.coords])
    for e, (u, v) in enumerate(p.elements):
        if forces is None:
            ax.plot(*xy[[u, v]].T, color="0.4", lw=1.5)
        else:
            N = forces[e]
            ax.plot(*xy[[u, v]].T, color="tab:red" if N > 1e-9 else "tab:blue" if N < -1e-9 else "0.7",
                    lw=0.8 + 3 * abs(N) / max(map(abs, forces)))
    ax.scatter(*xy.T, zorder=3, color="k", s=12)
    for i, flags in p.supports:
        ax.plot(*xy[i], marker="^" if all(flags) else "o", ms=12, mfc="none", mec="k")
    for i, (px, py) in enumerate(p.loads):
        if py:
            ax.annotate("", xy=xy[i], xytext=xy[i] + [0, 0.45], arrowprops=dict(arrowstyle="->", color="tab:green"))
    ax.set_aspect("equal"); ax.axis("off")

fig, ax = plt.subplots(figsize=(9, 2.4)); draw(ax, truss); ax.set_title("Geometry, supports and loads", pad=18); plt.show()"""),
    md("""## 2. An untrusted floating-point solve

Assemble the equilibrium system `A z = b` (unknowns: one force density per element,
one reaction per restrained DOF) and solve it with `numpy` in double precision."""),
    code("""A, b = ef.equilibrium_system(truss)
z = np.linalg.solve(np.array(A, dtype=float), np.array(b, dtype=float))
m = len(truss.elements)
q_float, r_float = z[:m], z[m:]
print("residual ||A z - b||_inf =", np.abs(np.array(A, float) @ z - np.array(b, float)).max())
print("q (float):", np.round(q_float, 6))"""),
    md("""## 3. Naive certificate: the exact value of each float

`Fraction(x)` is the exact rational value of the double `x`. The floating-point
answer is *almost* right, but almost is not equilibrium: we expect the checker to reject it."""),
    code("""def reactions_field(p, values):
    r = [[Fraction(0)] * p.dim for _ in range(p.n)]
    for (i, k), val in zip(p.restrained_dofs(), values):
        r[i][k] = val
    return r

naive = ef.to_certificate(truss, [Fraction(x) for x in q_float],
                          reactions_field(truss, [Fraction(x) for x in r_float]))
print("example entry:", naive["elements"][0]["q"])
t0 = time.time(); [res] = ef.check([naive]); dt = time.time() - t0
print(f"{'VERIFIED' if res.ok else 'REJECTED'} in {dt:.1f}s", "" if res.ok else f"-- {res.error}")"""),
    md("""## 4. Rationalised certificate

Round each float to the nearest fraction with a small denominator
(`Fraction.limit_denominator`). This is still an untrusted heuristic: if it picks the
wrong rationals, the checker will say so."""),
    code("""rat = lambda x: Fraction(x).limit_denominator(10_000)
cert = ef.to_certificate(truss, [rat(x) for x in q_float], reactions_field(truss, [rat(x) for x in r_float]))
t0 = time.time(); [res] = ef.check([cert]); dt = time.time() - t0
print(f"{'VERIFIED' if res.ok else 'REJECTED'} in {dt:.1f}s", "" if res.ok else f"-- {res.error}")

q_exact, r_exact = ef.solve_exact(truss)
print("matches the exact rational solve:", [rat(x) for x in q_float] == q_exact)
print("q:", [str(x) for x in q_exact])"""),
    md("""## 5. Tampering is detected

Change one force density by 1/1000. The modified certificate is still close to the
floating-point solution, but it is no longer an equilibrium."""),
    code("""import copy
bad = copy.deepcopy(cert)
q0 = Fraction(bad["elements"][3]["q"]["num"], bad["elements"][3]["q"]["den"]) + Fraction(1, 1000)
bad["elements"][3]["q"] = {"num": q0.numerator, "den": q0.denominator}

# Reactions on a DOF that is not restrained are also rejected:
bad2 = copy.deepcopy(cert)
bad2["reactions"][6][0] = {"num": 1, "den": 1}   # horizontal reaction at the roller

for name, c in [("perturbed q", bad), ("reaction at a free DOF", bad2)]:
    [res] = ef.check([c])
    print(f"{name:>24}: {'VERIFIED' if res.ok else 'REJECTED'}", "" if res.ok else f"-- {res.error}")"""),
    md("""## 6. Member forces

Axial force `N = q · L` (this step uses a square root, so it is computed in floating
point for display only; the certified quantity is the exact force density `q`).
Red = tension, blue = compression."""),
    code("""N = ef.axial_forces(truss, q_exact)
fig, ax = plt.subplots(figsize=(9, 2.4)); draw(ax, truss, N); ax.set_title("Axial forces (red tension, blue compression)", pad=18); plt.show()
for e, ((u, v), n_e) in enumerate(zip(truss.elements, N)):
    print(f"element {e:2d} ({u:2d},{v:2d}): N = {n_e:+8.3f}")"""),
    md("""## 7. Batch checking

The checker takes many certificates per call; most of the cost is the one-off loading of
the Lean environment."""),
    code("""certs = []
for p in range(1, 9):
    t = ef.warren_truss(p, height=Fraction(7, 10))
    certs.append(ef.to_certificate(t, *ef.solve_exact(t)))
t0 = time.time(); results = ef.check(certs); dt = time.time() - t0
print(f"{sum(r.ok for r in results)}/{len(results)} verified in {dt:.1f}s total")
print("sizes (nodes, elements):", [(r.nodes, r.elements) for r in results])"""),
    md("""## What exactly was verified?

For each `VERIFIED` certificate, Lean constructed a `VerifiedTruss`, which contains
a proof that

* every element joins two distinct nodes at distinct positions,
* there is at least one support, and every supported node belongs to an element,
* reactions act only on restrained degrees of freedom,
* every node is in exact equilibrium: `Σ q_e (x_other − x_i) + P_i + r_i = 0`.

From the library theorems it then follows (no further checking needed) that loads plus
reactions sum to zero (`VerifiedTruss.force_balance`) and, in 2D, have zero net moment
(`Mesh.Equilibrium.moment_balance`).

**Not verified:** that the JSON describes the structure you intend, that a pin-jointed
model is appropriate, member strength, buckling, deflections, connection design,
load combinations, or compliance with any design code. Those remain the responsibility
of a qualified engineer."""),
]

nb = nbf.v4.new_notebook(cells=cells, metadata={
    "kernelspec": {"name": "python3", "display_name": "Python 3", "language": "python"},
    "language_info": {"name": "python"}})
nbf.write(nb, "EngFacts_truss_certificates.ipynb")
print("wrote EngFacts_truss_certificates.ipynb")
