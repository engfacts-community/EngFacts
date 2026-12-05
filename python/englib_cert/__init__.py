"""englib_cert: produce Englib certificates in Python and check them with Lean.

Standard library only (exact arithmetic with ``fractions.Fraction``). One
producer per certificate kind of the Lean checker (see
``docs/certificate-format.md`` in the Englib repository):

========================  ==========================================================
kind                      producer
========================  ==========================================================
``truss-equilibrium``     ``solve_exact`` + ``to_certificate`` (``TrussProblem``)
``truss-design``          ``design_certificate`` (``Member``)
``truss-stability``       ``stability_certificate``, ``assembly_certificate``
``dlti-lyapunov``         ``lyapunov_certificate``
``ctlti-lyapunov``        ``ct_lyapunov_certificate``
``pipe-network``          ``pipe_network_certificate`` (``PipeNetwork``)
``dc-power-flow``         ``dc_power_flow_certificate`` (``DCGrid``; N−1, generators)
``vibration-frequency``   ``frequency_certificate``
``forced-vibration``      ``forced_vibration_certificate``
``vibration-decay``       ``vibration_decay_certificate``
``static-equilibrium``    ``static_equilibrium_certificate``
``k-eff-bounds``          ``k_eff_certificate``
``k-eff-validation``      ``k_eff_validation_certificate``
``core-cooling``          ``core_cooling_certificate``
``steam-generator``       ``steam_generator_certificate``
``containment``           ``containment_certificate``
``pump``                  ``pump_certificate``
``heat-exchanger``        ``heat_exchanger_certificate``
``ac-grid``               ``ac_grid_certificate``
``spring``                ``spring_certificate``
``joint-group``           ``joint_group_certificate``
``pid``                   ``pid_certificate``
``chemical-equilibrium``  ``chemical_equilibrium_certificate``
``column``                ``column_certificate``
``bill``                  ``bill_certificate``
``cables``                ``cables_certificate``
``pv-string``             ``pv_string_certificate``
``erlang``                ``erlang_certificate``
``clash``                 ``clash_certificate``
``root``                  ``root_certificate``
``buckling``              ``buckling_certificate``
``potential-network``     ``potential_network_certificate``
``robust``                ``robust_certificate``
``combinations``          ``combinations_certificate``
``linear-system``         ``linear_system_certificate``
``plastic-collapse``      ``plastic_collapse_certificate``
``lp-optimal``            ``lp_optimal_certificate``
``sprayer``               ``sprayer_certificate``
``stall``                 ``stall_certificate``
``sterilization``         ``sterilization_certificate``
``deadweight``            ``deadweight_certificate``
``grade``                 ``grade_certificate``
``biogas``                ``biogas_certificate``
``contour``               ``contour_certificate``
``break-even``            ``break_even_certificate``
``scaffold``              ``scaffold_certificate``
``thermal-shock``         ``thermal_shock_certificate``
``motion-profile``        ``motion_profile_certificate``
``divider``               ``divider_certificate``
``recycling``             ``recycling_certificate``
``risk-reserve``           ``risk_reserve_certificate``
``landauer``              ``landauer_certificate``
``traverse``              ``traverse_certificate``
``runoff``                ``runoff_certificate``
``compost``               ``compost_certificate``
``conveyor``              ``conveyor_certificate``
``torsion-box``           ``torsion_box_certificate``
``pcr``                   ``pcr_certificate``
``bragg``                 ``bragg_certificate``
``following``             ``following_certificate``
``ramp``                  ``ramp_certificate``
``capacity``              ``capacity_certificate``
``draught``               ``draught_certificate``
``loan``                  ``loan_certificate``
``weight-balance``        ``weight_balance_certificate``
``hazard``                ``hazard_certificate``
``parcel-area``           ``parcel_area_certificate``
``ald``                   ``ald_certificate``
``irrigation``            ``irrigation_certificate``
``aeration``              ``aeration_certificate``
``remediation``           ``remediation_certificate``
``crack``                 ``crack_certificate``
``bearing``               ``bearing_certificate``
``fibre``                 ``fibre_certificate``
``joists``                ``joists_certificate``
``reverberation``         ``reverberation_certificate``
``vessel``                ``vessel_certificate``
``retaining-wall``        ``retaining_wall_certificate``
``boiler``                ``boiler_certificate``
``turbine``               ``turbine_certificate``
``wet-steam``             ``wet_steam_certificate``
``wet-turbine``           ``wet_turbine_certificate``
``water``                 ``water_certificate``
``braking``               ``braking_certificate``
``route``                 ``route_certificate``
``risk``                  ``risk_certificate``
``cable``                 ``cable_certificate``
``storeys``               ``storeys_certificate``
``logic``                 ``logic_certificate``
``amplifier``             ``amplifier_certificate``
``queue``                 ``queue_certificate``
``sampling``              ``sampling_certificate``
``dosing``                ``dosing_certificate``
``tolerance``             ``tolerance_certificate``
``concrete-section``      ``concrete_section_certificate``
``schedule``              ``schedule_certificate``
``floating``              ``floating_certificate``
``drift``                 ``drift_certificate``
``footing``               ``footing_certificate``
``heat-loss``             ``heat_loss_certificate``
``flash``                 ``flash_certificate``
``storage``               ``storage_certificate``
``pipe-loss``             ``pipe_loss_certificate``
``fatigue``               ``fatigue_certificate``
``circuit``               ``circuit_certificate`` (``Branch``)
``beam``                  ``beam_certificate``
``frame``                 ``frame_certificate`` (``FrameMember``)
``nuclear-steel``         ``nuclear_steel_certificate``
``main-circuit``          ``main_circuit_certificate``
``worker-dose``           ``worker_dose_certificate``
``cash-flow``             ``cash_flow_certificate``
========================  ==========================================================

``check(certs)`` runs ``englib-check`` from a built Englib checkout and
returns one ``CheckResult`` per certificate. Inside the repository the
checkout is found automatically; for an installed package set the
environment variable ``ENGLIB_HOME`` (or pass ``checker=``). The producers
themselves need no Lean installation.

The producers are **untrusted**: the Lean checker decides. A verified
certificate establishes that the *stated mathematical model* has the claimed
property. It does not establish that a physical structure or system is safe;
see DISCLAIMER.md in the Englib repository.
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import tempfile
from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

Vec = list[Fraction]

#: Englib checkout used by ``check`` (default: the repository containing this
#: package; set the ENGLIB_HOME environment variable for an installed package).
ENGLIB_HOME = Path(os.environ.get("ENGLIB_HOME", Path(__file__).resolve().parents[2]))


@dataclass
class TrussProblem:
    """A pin-jointed truss: node coordinates, elements, loads and supports."""

    coords: list[Vec]
    elements: list[tuple[int, int]]
    loads: list[Vec]
    #: ``(node, restrained_flags)``, one flag per spatial dimension.
    supports: list[tuple[int, list[bool]]] = field(default_factory=list)

    @property
    def n(self) -> int:
        return len(self.coords)

    @property
    def dim(self) -> int:
        return len(self.coords[0]) if self.coords else 0

    def restrained_dofs(self) -> list[tuple[int, int]]:
        """Distinct restrained ``(node, dof)`` pairs, in support order."""
        seen: list[tuple[int, int]] = []
        for node, flags in self.supports:
            for k, f in enumerate(flags):
                if f and (node, k) not in seen:
                    seen.append((node, k))
        return seen


def warren_truss(panels: int, load: Fraction | int = -10, height: Fraction | int = 1) -> TrussProblem:
    """Warren truss with ``panels`` panels of width 2.

    Bottom nodes ``0..panels`` at ``(2i, 0)``; top nodes ``panels+1 ..`` at
    ``(2i+1, height)``. Pinned at node 0, vertical roller at node ``panels``,
    vertical load ``load`` at every top node.
    """
    if panels < 1:
        raise ValueError("panels must be >= 1")
    F = Fraction
    bottom = [[F(2 * i), F(0)] for i in range(panels + 1)]
    top = [[F(2 * i + 1), F(height)] for i in range(panels)]
    coords = bottom + top
    t = lambda i: panels + 1 + i  # index of top node i
    elements: list[tuple[int, int]] = []
    elements += [(i, i + 1) for i in range(panels)]          # bottom chord
    elements += [(t(i), t(i + 1)) for i in range(panels - 1)]  # top chord
    for i in range(panels):                                    # diagonals
        elements += [(i, t(i)), (t(i), i + 1)]
    loads = [[F(0), F(0)] for _ in coords]
    for i in range(panels):
        loads[t(i)] = [F(0), F(load)]
    supports = [(0, [True, True]), (panels, [False, True])]
    return TrussProblem(coords, elements, loads, supports)


def equilibrium_system(p: TrussProblem) -> tuple[list[list[Fraction]], list[Fraction]]:
    """Assemble ``A z = b`` with unknowns ``z = (q_0..q_{m-1}, reactions...)``.

    Row ``(i, k)`` is nodal equilibrium of node ``i`` in direction ``k``.
    """
    d, m = p.dim, len(p.elements)
    dofs = p.restrained_dofs()
    rows = p.n * d
    A = [[Fraction(0)] * (m + len(dofs)) for _ in range(rows)]
    b = [Fraction(0)] * rows
    for e, (u, v) in enumerate(p.elements):
        for k in range(d):
            A[u * d + k][e] += p.coords[v][k] - p.coords[u][k]
            A[v * d + k][e] += p.coords[u][k] - p.coords[v][k]
    for j, (i, k) in enumerate(dofs):
        A[i * d + k][m + j] = Fraction(1)
    for i in range(p.n):
        for k in range(d):
            b[i * d + k] = -p.loads[i][k]
    return A, b


def gauss_solve(A: Sequence[Sequence[Fraction]], b: Sequence[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination for a square nonsingular rational system."""
    n = len(A)
    if any(len(row) != n for row in A):
        raise ValueError(f"system is {n} x {len(A[0])}: truss is not statically determinate")
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            raise ValueError("singular system: truss is a mechanism")
        M[c], M[piv] = M[piv], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def solve_exact(p: TrussProblem) -> tuple[list[Fraction], list[Vec]]:
    """Return force densities ``q`` and the reaction field ``r`` (per node)."""
    A, b = equilibrium_system(p)
    z = gauss_solve(A, b)
    m = len(p.elements)
    r = [[Fraction(0)] * p.dim for _ in range(p.n)]
    for j, (i, k) in enumerate(p.restrained_dofs()):
        r[i][k] = z[m + j]
    return z[:m], r


def _rat(x: Fraction | int) -> dict:
    x = Fraction(x)
    return {"num": x.numerator, "den": x.denominator}


def to_certificate(p: TrussProblem, q: Iterable[Fraction], r: Sequence[Vec]) -> dict:
    """Encode a claimed solution in the Englib certificate format."""
    return {
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v, "q": _rat(qe)} for (u, v), qe in zip(p.elements, q)],
        "loads": [[_rat(x) for x in row] for row in p.loads],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
        "reactions": [[_rat(x) for x in row] for row in r],
    }


# ---------------------------------------------------------------------------
# Design certificates: equilibrium + member strength and buckling
# (kind = "truss-design")
# ---------------------------------------------------------------------------

#: Rational lower bound for π² used by the Lean checker (``piSqLower``).
PI_SQ_LOWER = Fraction(9869, 1000)


@dataclass
class Member:
    """Section and material of a member (coherent units, e.g. m², Pa, m⁴)."""

    area: Fraction
    allowable_stress: Fraction
    yield_stress: Fraction
    young_modulus: Fraction
    second_moment: Fraction


#: Buckling laws known to the checker, as ``(name, version)``.
EULER_V1 = ("euler", 1)
JOHNSON_V1 = ("johnson-parabola", 1)
#: Strength law known to the checker.
ALLOWABLE_STRESS_V1 = ("allowable-stress", 1)


@dataclass(frozen=True)
class Buckling:
    """A buckling law with all its parameters (nothing is assumed by default).

    ``pi_sq`` is the rational used in place of π²; the checker rejects it
    unless it is a certified lower bound."""

    law: tuple[str, int]
    factor: Fraction
    length_factor: Fraction
    pi_sq: Fraction


def member_utilisation(p: TrussProblem, q: Sequence[Fraction], members: Sequence[Member],
                       buckling: Buckling) -> list[tuple[float, float]]:
    """Floating-point utilisations ``(strength, buckling)`` per member, under the
    laws of the certificate (buckling is ``0`` in tension). For display only:
    the checker decides exactly, and also checks the range of the law."""
    if buckling.law not in (EULER_V1, JOHNSON_V1):
        raise ValueError(f"unknown buckling law {buckling.law}")
    out = []
    for (u, v), qe, mb in zip(p.elements, q, members):
        L2 = sum((float(p.coords[v][k]) - float(p.coords[u][k])) ** 2 for k in range(p.dim))
        N = float(qe) * math.sqrt(L2)
        strength = abs(N) / float(mb.area * mb.allowable_stress)
        T = float(buckling.length_factor) ** 2 * L2
        euler = math.pi ** 2 * float(mb.young_modulus * mb.second_moment) / T
        if buckling.law == EULER_V1:
            load = euler
        else:
            squash = float(mb.area * mb.yield_stress)
            load = squash * (1 - squash / (4 * euler))
        out.append((strength, abs(N) * float(buckling.factor) / load if qe < 0 else 0.0))
    return out


def design_certificate(p: TrussProblem, members: Sequence[Member], buckling: Buckling,
                       q: Sequence[Fraction] | None = None, r: Sequence[Vec] | None = None,
                       strength_law: tuple[str, int] = ALLOWABLE_STRESS_V1) -> dict:
    """A ``truss-design`` certificate: the exact equilibrium state (solved
    here unless ``q``, ``r`` are given), member properties and the laws."""
    if q is None or r is None:
        q, r = solve_exact(p)
    cert = {"kind": "truss-design", **to_certificate(p, q, r)}
    cert["members"] = [{"area": _rat(m.area), "allowableStress": _rat(m.allowable_stress),
                        "yieldStress": _rat(m.yield_stress),
                        "youngModulus": _rat(m.young_modulus), "secondMoment": _rat(m.second_moment)}
                       for m in members]
    cert["strengthLaw"] = {"name": strength_law[0], "version": strength_law[1]}
    cert["bucklingLaw"] = {"name": buckling.law[0], "version": buckling.law[1]}
    cert["bucklingFactor"] = _rat(Fraction(buckling.factor))
    cert["effectiveLengthFactor"] = _rat(Fraction(buckling.length_factor))
    cert["piSqLower"] = _rat(Fraction(buckling.pi_sq))
    return cert


# ---------------------------------------------------------------------------
# Stability / mechanism certificates (kind = "truss-stability")
# ---------------------------------------------------------------------------

def sorted_restrained_dofs(p: TrussProblem) -> list[tuple[int, int]]:
    """Restrained ``(node, dof)`` pairs sorted by ``node * d + dof``.

    This is the row order of the reaction part of a right inverse."""
    return sorted(set(p.restrained_dofs()))


def statics_matrix(p: TrussProblem) -> list[list[Fraction]]:
    """``S = [A | E]``: rows ``node*d + dof``, columns elements then sorted restrained DOFs."""
    d, m = p.dim, len(p.elements)
    dofs = sorted_restrained_dofs(p)
    S = [[Fraction(0)] * (m + len(dofs)) for _ in range(p.n * d)]
    for e, (u, v) in enumerate(p.elements):
        for k in range(d):
            S[u * d + k][e] += p.coords[v][k] - p.coords[u][k]
            S[v * d + k][e] += p.coords[u][k] - p.coords[v][k]
    for j, (i, k) in enumerate(dofs):
        S[i * d + k][m + j] = Fraction(1)
    return S


def _transpose(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*X)]


def _matmul(X: Sequence[Sequence[Fraction]], Y: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    Yt = _transpose(Y)
    return [[sum((a * b for a, b in zip(row, col)), Fraction(0)) for col in Yt] for row in X]


def _rref(X: Sequence[Sequence[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Exact reduced row echelon form and pivot columns."""
    M = [list(r) for r in X]
    rows, cols = len(M), len(M[0]) if M else 0
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return M, pivots


def left_null_vector(S: Sequence[Sequence[Fraction]]) -> list[Fraction] | None:
    """A nonzero ``u`` with ``Sᵀ u = 0``, or ``None`` if ``S`` has full row rank."""
    St = _transpose(S)
    R, piv = _rref(St)
    nvars = len(S)
    free = [c for c in range(nvars) if c not in piv]
    if not free:
        return None
    f = free[0]
    u = [Fraction(0)] * nvars
    u[f] = Fraction(1)
    for row, c in enumerate(piv):
        u[c] = -R[row][f]
    # scale to integers for readability
    from math import lcm
    den = lcm(*(x.denominator for x in u))
    return [x * den for x in u]


def inverse(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Exact inverse of a nonsingular square matrix."""
    n = len(X)
    aug = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(X)]
    R, piv = _rref(aug)
    if piv[:n] != list(range(n)):
        raise ValueError("matrix is singular")
    return [row[n:] for row in R]


def stability_certificate(p: TrussProblem) -> dict:
    """Exact rank analysis of ``S = [A | E]``.

    * full row rank  -> ``rightInverse`` ``G = Sᵀ (S Sᵀ)⁻¹`` (equal to ``S⁻¹`` when
      ``S`` is square, i.e. when the truss is statically determinate);
    * otherwise      -> ``mechanism``: a nonzero ``u`` with ``Sᵀ u = 0``.
    """
    S = statics_matrix(p)
    cert: dict = {
        "kind": "truss-stability",
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v} for u, v in p.elements],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
    }
    u = left_null_vector(S)
    if u is None:
        St = _transpose(S)
        G = _matmul(St, inverse(_matmul(S, St)))
        cert["rightInverse"] = [[_rat(x) for x in row] for row in G]
    else:
        d = p.dim
        cert["mechanism"] = [[_rat(u[i * d + k]) for k in range(d)] for i in range(p.n)]
    return cert


def _independent(rows: list[list[Fraction]]) -> bool:
    return len(_rref(rows)[1]) == len(rows) if rows else True


def rigid_modes(p: TrussProblem) -> list[list[list[Fraction]]]:
    """The ``d(d+1)/2`` rigid motions, in the checker's order: translations
    ``e_0 .. e_{d-1}``, then for each pair ``k < l`` the rotation
    ``x_l e_k - x_k e_l``. Each is a displacement field (``n`` rows of ``d``)."""
    d = p.dim
    modes = []
    for a in range(d):
        modes.append([[Fraction(int(k == a)) for k in range(d)] for _ in range(p.n)])
    for k in range(d):
        for l in range(k + 1, d):
            mode = []
            for x in p.coords:
                v = [Fraction(0)] * d
                v[k], v[l] = Fraction(x[l]), -Fraction(x[k])
                mode.append(v)
            modes.append(mode)
    return modes


def assembly_sequence(p: TrussProblem, rigid_base: bool = False
                      ) -> tuple[list[dict], list[dict] | None] | None:
    """Greedy Henneberg-type assembly, or ``None``.

    Repeatedly places a node held by ``d`` independent constraints: members
    to nodes already placed, or *fixed* directions of the node. Each step
    lists the chosen constraints as ``{"element": j}`` or ``{"direction": k}``.

    * ``rigid_base=False`` (from the ground): fixed directions are the
      supports. Placing a node never prevents placing another, so the greedy
      search finds a sequence whenever one exists.
    * ``rigid_base=True``: fixed directions are chosen freely, up to
      ``d(d+1)/2`` of them (the *base*), as long as the rigid motions stay
      independent on them; the supports are checked separately. Returns
      ``(steps, base)``. This greedy choice is a heuristic.
    """
    d = p.dim
    restrained = set(p.restrained_dofs())
    D = d * (d + 1) // 2
    modes = rigid_modes(p) if rigid_base else []
    incident: list[list[int]] = [[] for _ in range(p.n)]
    for j, (a, b) in enumerate(p.elements):
        incident[a].append(j)
        incident[b].append(j)
    placed: set[int] = set()
    steps: list[dict] = []
    base: list[dict] = []
    base_rows: list[list[Fraction]] = []
    unit = lambda k: [Fraction(int(i == k)) for i in range(d)]

    def held_by(v: int) -> list[tuple[dict, list[Fraction]]]:
        cands: list[tuple[dict, list[Fraction]]] = []
        if not rigid_base:
            cands += [({"direction": k}, unit(k)) for k in range(d) if (v, k) in restrained]
        for j in incident[v]:
            a, b = p.elements[j]
            w = b if a == v else a
            if w in placed:
                cands.append(({"element": j},
                              [Fraction(p.coords[w][i]) - Fraction(p.coords[v][i]) for i in range(d)]))
        chosen: list[tuple[dict, list[Fraction]]] = []
        for c in cands:
            if len(chosen) < d and _independent([r for _, r in chosen] + [c[1]]):
                chosen.append(c)
        return chosen

    def place(v: int, chosen: list[tuple[dict, list[Fraction]]]) -> None:
        placed.add(v)
        steps.append({"node": v, "constraints": [c for c, _ in chosen]})
        for j in incident[v]:
            a, b = p.elements[j]
            work.append(b if a == v else a)

    work = deque(range(p.n))
    while len(placed) < p.n:
        while work:  # place every node held by d constraints
            v = work.popleft()
            if v not in placed and len(chosen := held_by(v)) == d:
                place(v, chosen)
        if len(placed) == p.n:
            break
        if not rigid_base:
            return None
        # rigid base: take the best-held node, complete it with base directions
        v, chosen = max(((v, held_by(v)) for v in range(p.n) if v not in placed),
                        key=lambda t: len(t[1]))
        for k in range(d):
            if len(chosen) == d:
                break
            row = [mode[v][k] for mode in modes]
            if (len(base) < D and _independent([r for _, r in chosen] + [unit(k)])
                    and _independent(base_rows + [row])):
                chosen.append(({"direction": k}, unit(k)))
                base.append({"node": v, "direction": k})
                base_rows.append(row)
        if len(chosen) < d:
            return None
        place(v, chosen)
    if rigid_base:
        if len(base) != D:
            return None
        # the supports must stop every rigid motion
        S = [[mode[i][k] for mode in modes] for i, k in restrained]
        if len(_rref(S)[1]) < D if S else D > 0:
            return None
        return steps, base
    return steps, None


def assembly_certificate(p: TrussProblem) -> dict | None:
    """A ``truss-stability`` certificate with an ``assembly`` sequence.

    Tries an assembly from the ground first, then one relative to a rigid
    base. Its size is linear in the truss (``d`` small integers per node),
    whereas a ``rightInverse`` has ``(m + r) · d n`` rationals. ``None`` when
    no sequence was found (a mechanism, or a stable truss that needs another
    certificate; use ``stability_certificate``)."""
    found = assembly_sequence(p) or assembly_sequence(p, rigid_base=True)
    if found is None:
        return None
    steps, base = found
    cert = {
        "kind": "truss-stability",
        "dim": p.dim,
        "coords": [[_rat(x) for x in row] for row in p.coords],
        "elements": [{"u": u, "v": v} for u, v in p.elements],
        "supports": [{"node": i, "restrained": flags} for i, flags in p.supports],
        "assembly": steps,
    }
    if base is not None:
        cert["base"] = base
    return cert


# ---------------------------------------------------------------------------
# Lyapunov certificates for x[k+1] = A x[k] (kind = "dlti-lyapunov")
# ---------------------------------------------------------------------------

Mat = list[list[Fraction]]


def _frac_matrix(A: Sequence[Sequence[Fraction | int | str]]) -> Mat:
    return [[Fraction(x) for x in row] for row in A]


def dlyap_exact(A: Sequence[Sequence[Fraction]], Q: Sequence[Sequence[Fraction]] | None = None) -> Mat:
    """Exact solution ``P`` of ``Aᵀ P A − P = −Q`` (default ``Q = I``).

    Solves the ``n² × n²`` linear system with exact Gauss–Jordan elimination;
    fine for the small state dimensions of typical controllers."""
    A = _frac_matrix(A)
    n = len(A)
    Q = _frac_matrix(Q) if Q is not None else [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    idx = lambda k, l: k * n + l
    N = n * n
    M = [[Fraction(0)] * N for _ in range(N)]
    rhs = [Fraction(0)] * N
    for i in range(n):
        for j in range(n):
            row = idx(i, j)
            for k in range(n):
                for l in range(n):
                    M[row][idx(k, l)] += A[k][i] * A[l][j]
            M[row][row] -= 1
            rhs[row] = -Q[i][j]
    sol = gauss_solve(M, rhs)
    return [[sol[idx(i, j)] for j in range(n)] for i in range(n)]


def ldl(M: Sequence[Sequence[Fraction]]) -> tuple[Mat, list[Fraction]]:
    """Exact ``M = L·diag(D)·Lᵀ`` for a symmetric positive definite ``M``.

    ``L`` is unit lower triangular. Raises ``ValueError`` if a pivot is not
    positive (``M`` is not positive definite)."""
    M = _frac_matrix(M)
    n = len(M)
    L = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        D[j] = M[j][j] - sum((L[j][k] ** 2 * D[k] for k in range(j)), Fraction(0))
        if D[j] <= 0:
            raise ValueError(f"not positive definite (pivot {j} = {D[j]})")
        for i in range(j + 1, n):
            L[i][j] = (M[i][j] - sum((L[i][k] * L[j][k] * D[k] for k in range(j)), Fraction(0))) / D[j]
    return L, D


def lyapunov_certificate(A: Sequence[Sequence[Fraction | int | str]],
                         P: Sequence[Sequence[Fraction]] | None = None,
                         eps: Fraction | None = None, rho: Fraction | None = None,
                         disturbance: Sequence[Fraction | int | str] | None = None,
                         eta: Fraction | int | str | None = None) -> dict:
    """Build a ``dlti-lyapunov`` certificate for ``x[k+1] = A x[k]``.

    With ``disturbance`` (componentwise bounds ``δ``, ``|w[k]ᵢ| ≤ δᵢ``), the
    certificate also covers ``x[k+1] = A x[k] + w[k]`` (fixed-point rounding,
    quantisation): the checker then proves an explicit ultimate bound
    (``ultimate_bound``). ``eta`` (default: halfway to the limit
    ``(1 + η) ρ < 1``) trades the decay rate for the size of the bound.

    By default ``P`` solves ``AᵀPA − P = −I`` exactly, so ``P ≽ I``; then
    ``ε = 1/2`` and ``ρ = 1 − 1/(2·trace P)`` always work. ``P``, ``ε`` and ``ρ``
    can be supplied instead (e.g. a rationalised floating-point ``P``).
    Raises ``ValueError`` when no certificate is found (e.g. ``A`` unstable).
    """
    A = _frac_matrix(A)
    n = len(A)
    P = _frac_matrix(P) if P is not None else dlyap_exact(A)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    if eps is None:
        eps = Fraction(1, 2)
    if rho is None:
        tr = sum((P[i][i] for i in range(n)), Fraction(0))
        if tr <= 0:
            raise ValueError("P is not positive definite: no certificate (is A unstable?)")
        rho = 1 - 1 / (2 * tr)
    eps, rho = Fraction(eps), Fraction(rho)
    M1 = [[P[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)]
    AtPA = _matmul(_matmul(_transpose(A), P), A)
    M2 = [[rho * P[i][j] - AtPA[i][j] for j in range(n)] for i in range(n)]
    try:
        L1, D1 = ldl(M1)
        L2, D2 = ldl(M2)
    except ValueError as e:
        raise ValueError(f"no Lyapunov certificate with these parameters: {e}") from None
    m = lambda X: [[_rat(x) for x in row] for row in X]
    cert = {
        "kind": "dlti-lyapunov",
        "A": m(A), "P": m(P), "epsilon": _rat(eps), "rho": _rat(rho),
        "L1": m(L1), "D1": [_rat(x) for x in D1],
        "L2": m(L2), "D2": [_rat(x) for x in D2],
    }
    if disturbance is not None:
        delta = [Fraction(d) for d in disturbance]
        if len(delta) != n:
            raise ValueError(f"disturbance needs {n} bounds")
        eta = Fraction(eta) if eta is not None else (1 / rho - 1) / 2
        cert["disturbance"] = {"bound": [_rat(d) for d in delta], "eta": _rat(eta)}
    return cert


def ultimate_bound(cert: dict) -> Fraction:
    """Exact ultimate bound ``(1 + 1/η) γ / ((1 − (1 + η) ρ) ε)`` on every
    ``x[k]ᵢ²`` of a ``dlti-lyapunov`` certificate with a ``disturbance``, where
    ``γ = Σᵢ Σⱼ |Pᵢⱼ| δᵢ δⱼ`` (the value ``englib-check`` proves)."""
    f = lambda r: Fraction(r["num"], r["den"])
    P = [[f(x) for x in row] for row in cert["P"]]
    d = [f(x) for x in cert["disturbance"]["bound"]]
    eta, rho, eps = f(cert["disturbance"]["eta"]), f(cert["rho"]), f(cert["epsilon"])
    n = len(P)
    gamma = sum((abs(P[i][j]) * d[i] * d[j] for i in range(n) for j in range(n)), Fraction(0))
    return (1 + 1 / eta) * gamma / ((1 - (1 + eta) * rho) * eps)


def clyap_exact(A: Sequence[Sequence[Fraction]], Q: Sequence[Sequence[Fraction]] | None = None) -> Mat:
    """Exact solution ``P`` of ``Aᵀ P + P A = −Q`` (default ``Q = I``).

    Solves the ``n² × n²`` linear system with exact Gauss–Jordan elimination.
    Raises ``ValueError`` if the system is singular (``A`` has eigenvalues
    ``λ, μ`` with ``λ + μ = 0``, e.g. on the imaginary axis)."""
    A = _frac_matrix(A)
    n = len(A)
    Q = _frac_matrix(Q) if Q is not None else [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    idx = lambda k, l: k * n + l
    N = n * n
    M = [[Fraction(0)] * N for _ in range(N)]
    rhs = [Fraction(0)] * N
    for i in range(n):
        for j in range(n):
            row = idx(i, j)
            for k in range(n):
                M[row][idx(k, j)] += A[k][i]   # (Aᵀ P)_ij = Σ_k A_ki P_kj
                M[row][idx(i, k)] += A[k][j]   # (P A)_ij  = Σ_k P_ik A_kj
            rhs[row] = -Q[i][j]
    try:
        sol = gauss_solve(M, rhs)
    except (ZeroDivisionError, ValueError, StopIteration):
        raise ValueError("Lyapunov equation is singular: no certificate (is A unstable?)") from None
    return [[sol[idx(i, j)] for j in range(n)] for i in range(n)]


def ct_lyapunov_certificate(A: Sequence[Sequence[Fraction | int | str]],
                            P: Sequence[Sequence[Fraction]] | None = None,
                            eps: Fraction | None = None, alpha: Fraction | None = None,
                            Q: Sequence[Sequence[Fraction]] | None = None,
                            maximize_alpha: bool = False, digits: int = 4) -> dict:
    """Build a ``ctlti-lyapunov`` certificate for ``ẋ = A x``.

    By default ``P`` solves ``AᵀP + PA = −Q`` exactly (``Q = I`` unless given);
    then ``ε = 1/(2·trace P⁻¹)`` (at most half the smallest eigenvalue of ``P``),
    and for ``Q = I`` the rate ``α = 1/(4·trace P)`` always works when ``A`` is
    Hurwitz. With ``maximize_alpha=True``, ``α`` is the
    largest value (rounded down to ``digits`` significant digits) for which
    ``Q − 2αP`` is positive definite, found by bisection with exact ``LDLᵀ``
    factorisations. A well-scaled ``Q`` (e.g. an energy weighting) gives much
    sharper rates. ``P``, ``ε`` and ``α`` can be supplied instead. Raises
    ``ValueError`` when no certificate is found (e.g. ``A`` unstable).
    """
    A = _frac_matrix(A)
    n = len(A)
    P = _frac_matrix(P) if P is not None else clyap_exact(A, Q)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    if alpha is None and maximize_alpha:
        At = _transpose(A)
        AtP, PA = _matmul(At, P), _matmul(P, A)
        Qeff = [[-(AtP[i][j] + PA[i][j]) for j in range(n)] for i in range(n)]
        shifted = lambda a: [[Qeff[i][j] - 2 * a * P[i][j] for j in range(n)] for i in range(n)]
        if not _positive_definite(Qeff):
            raise ValueError("-(AᵀP + PA) is not positive definite: no certificate (is A unstable?)")
        lo, hi = Fraction(0), min(Qeff[i][i] / (2 * P[i][i]) for i in range(n) if P[i][i] > 0)
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _positive_definite(shifted(mid)) else (lo, mid)
        if lo == 0:
            raise ValueError("no positive decay rate: no certificate")
        e = math.floor(math.log10(lo)) - digits + 1
        alpha = Fraction(math.floor(lo / Fraction(10) ** e)) * Fraction(10) ** e
    if eps is None or alpha is None:
        try:
            Pinv = inverse(P)
        except (ZeroDivisionError, ValueError, StopIteration):
            raise ValueError("P is singular: no certificate (is A unstable?)") from None
        tr, tr_inv = (sum((X[i][i] for i in range(n)), Fraction(0)) for X in (P, Pinv))
        if tr <= 0 or tr_inv <= 0:
            raise ValueError("P is not positive definite: no certificate (is A unstable?)")
        eps = eps if eps is not None else 1 / (2 * tr_inv)
        alpha = alpha if alpha is not None else 1 / (4 * tr)
    eps, alpha = Fraction(eps), Fraction(alpha)
    M1 = [[P[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)]
    At = _transpose(A)
    AtP, PA = _matmul(At, P), _matmul(P, A)
    M2 = [[-(AtP[i][j] + PA[i][j]) - 2 * alpha * P[i][j] for j in range(n)] for i in range(n)]
    try:
        L1, D1 = ldl(M1)
        L2, D2 = ldl(M2)
    except ValueError as e:
        raise ValueError(f"no Lyapunov certificate with these parameters: {e}") from None
    m = lambda X: [[_rat(x) for x in row] for row in X]
    return {
        "kind": "ctlti-lyapunov",
        "A": m(A), "P": m(P), "epsilon": _rat(eps), "alpha": _rat(alpha),
        "L1": m(L1), "D1": [_rat(x) for x in D1],
        "L2": m(L2), "D2": [_rat(x) for x in D2],
    }


# ---------------------------------------------------------------------------
# Water distribution networks (kind = "pipe-network")
# ---------------------------------------------------------------------------

@dataclass
class PipeNetwork:
    """Pipes ``(u, v, r)`` with head loss ``r Q |Q|``; reservoirs ``{node: head}``;
    demand per node. Coherent units, e.g. m, m³/s, s²/m⁵."""

    n: int
    pipes: list[tuple[int, int, Fraction]]
    reservoirs: dict[int, Fraction]
    demands: list[Fraction]


def _solve_dense(M: list[list[float]], b: list[float]) -> list[float]:
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) < 1e-300:
            raise ValueError("singular Jacobian")
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def solve_pipe_network(net: PipeNetwork, iters: int = 100) -> tuple[list[float], list[float]]:
    """Floating-point steady state by Newton's method (untrusted): flows and heads."""
    m, junctions = len(net.pipes), [i for i in range(net.n) if i not in net.reservoirs]
    col = {i: m + k for k, i in enumerate(junctions)}
    Q = [0.01] * m
    H = [float(net.reservoirs.get(i, 0)) for i in range(net.n)]
    if junctions:
        h0 = max(float(h) for h in net.reservoirs.values())
        for i in junctions:
            H[i] = h0
    for _ in range(iters):
        F, J = [], []
        for e, (u, v, r) in enumerate(net.pipes):
            row = [0.0] * (m + len(junctions))
            row[e] = -2 * float(r) * max(abs(Q[e]), 1e-9)
            if u in col:
                row[col[u]] += 1
            if v in col:
                row[col[v]] -= 1
            F.append(H[u] - H[v] - float(r) * Q[e] * abs(Q[e]))
            J.append(row)
        for i in junctions:
            row = [0.0] * (m + len(junctions))
            out = float(net.demands[i])
            for e, (u, v, _) in enumerate(net.pipes):
                if u == i:
                    row[e] += 1; out += Q[e]
                if v == i:
                    row[e] -= 1; out -= Q[e]
            F.append(out)
            J.append(row)
        if max(abs(f) for f in F) < 1e-13:
            break
        dx = _solve_dense(J, [-f for f in F])
        Q = [q + d for q, d in zip(Q, dx[:m])]
        for i in junctions:
            H[i] += dx[col[i]]
    return Q, H


def pipe_network_certificate(net: PipeNetwork, max_den: int = 10**9) -> dict:
    """A ``pipe-network`` certificate: continuity exact, energy within a tolerance.

    Solves in floating point, then rationalises the flows of the pipes that
    close loops, computes all other flows **exactly** from continuity on a
    spanning forest rooted at the reservoirs, and propagates heads exactly
    along that forest. Only loop-closing pipes keep an energy residual; the
    tolerance is the largest residual (zero for branched networks)."""
    Qf, _ = solve_pipe_network(net)
    m = len(net.pipes)
    incident: list[list[int]] = [[] for _ in range(net.n)]
    for e, (u, v, _) in enumerate(net.pipes):
        incident[u].append(e)
        incident[v].append(e)
    parent: dict[int, int | None] = {i: None for i in net.reservoirs}
    order = list(net.reservoirs)
    queue = deque(order)
    while queue:  # multi-source BFS: a forest with one reservoir per tree
        i = queue.popleft()
        for e in incident[i]:
            u, v, _ = net.pipes[e]
            w = v if u == i else u
            if w not in parent:
                parent[w] = e
                order.append(w)
                queue.append(w)
    if len(parent) < net.n:
        raise ValueError("some junction is not connected to a reservoir")
    tree = {e for e in parent.values() if e is not None}
    Q: list[Fraction | None] = [None] * m
    for e in range(m):
        if e not in tree:
            Q[e] = Fraction(Qf[e]).limit_denominator(max_den)
    for i in reversed(order):  # leaves first: solve continuity for the parent pipe
        e = parent[i]
        if e is None:
            continue
        out = Fraction(-net.demands[i])  # required net outflow at junction i
        for f in incident[i]:
            if f != e:
                u, v, _ = net.pipes[f]
                out -= Q[f] if u == i else -Q[f]
        u, v, _ = net.pipes[e]
        Q[e] = out if u == i else -out
    H: dict[int, Fraction] = dict(net.reservoirs)
    for i in order:  # parents first: exact heads along the forest
        e = parent[i]
        if e is None:
            continue
        u, v, r = net.pipes[e]
        loss = r * Q[e] * abs(Q[e])
        H[i] = H[u] - loss if v == i else H[v] + loss
    residual = max((abs(H[u] - H[v] - r * Q[e] * abs(Q[e])) for e, (u, v, r) in enumerate(net.pipes)),
                   default=Fraction(0))
    tol = Fraction(-((-residual * 10**12) // 1), 10**12)  # round up to 1e-12
    return {
        "kind": "pipe-network",
        "pipes": [{"u": u, "v": v, "resistance": _rat(r)} for u, v, r in net.pipes],
        "reservoirs": [{"node": i, "head": _rat(h)} for i, h in net.reservoirs.items()],
        "demands": [_rat(d) for d in net.demands],
        "flows": [_rat(q) for q in Q],
        "heads": [_rat(H[i]) for i in range(net.n)],
        "tolerance": _rat(tol),
    }


# ---------------------------------------------------------------------------
# DC power flow (kind = "dc-power-flow")
# ---------------------------------------------------------------------------

@dataclass
class DCGrid:
    """Lines ``(u, v, susceptance, limit)`` in p.u., a slack bus, and the
    injection (generation minus load) at every bus (slack entry ignored)."""

    n: int
    lines: list[tuple[int, int, Fraction, Fraction]]
    slack: int
    injections: list[Fraction]


def dc_power_flow(grid: DCGrid) -> list[Fraction]:
    """Exact bus angles: solve ``B' θ = P`` with the slack row and column
    removed (``B`` the bus susceptance matrix). Raises ``ValueError`` if the
    grid is not connected."""
    others = [i for i in range(grid.n) if i != grid.slack]
    idx = {bus: k for k, bus in enumerate(others)}
    B = [[Fraction(0)] * len(others) for _ in others]
    for u, v, b, _ in grid.lines:
        for a, c in ((u, v), (v, u)):
            if a in idx:
                B[idx[a]][idx[a]] += b
                if c in idx:
                    B[idx[a]][idx[c]] -= b
    theta = gauss_solve(B, [Fraction(grid.injections[i]) for i in others]) if others else []
    angles = [Fraction(0)] * grid.n
    for i in others:
        angles[i] = theta[idx[i]]
    return angles


def line_flows(grid: DCGrid, angles: Sequence[Fraction]) -> list[Fraction]:
    return [b * (angles[u] - angles[v]) for u, v, b, _ in grid.lines]


def n1_contingencies(grid: DCGrid, emergency: Sequence[Fraction]) -> list[dict]:
    """Post-contingency angles for every single line outage (exact).

    Raises ``ValueError`` naming the first outage that islands the grid or
    overloads a remaining line beyond ``emergency``: then the grid is not
    N−1 secure and no certificate exists."""
    out = []
    for k in range(len(grid.lines)):
        reduced = DCGrid(grid.n, [l for j, l in enumerate(grid.lines) if j != k], grid.slack,
                         grid.injections)
        try:
            angles = dc_power_flow(reduced)
        except ValueError:
            raise ValueError(f"not N-1 secure: the outage of line {k} islands part of the grid") from None
        for j, (u, v, b, _) in enumerate(grid.lines):
            if j != k and abs(b * (angles[u] - angles[v])) > emergency[j]:
                f = float(b * (angles[u] - angles[v]))
                raise ValueError(f"not N-1 secure: after the outage of line {k}, line {j} carries "
                                 f"{f:+.3f} p.u. > emergency limit {float(emergency[j]):.3f}")
        out.append({"line": k, "angles": [_rat(a) for a in angles]})
    return out


def redispatch(grid: DCGrid, generators: Sequence[tuple[int, Fraction, Fraction, Fraction]],
               k: int) -> tuple[list[Fraction], list[Fraction]]:
    """Injections and generator outputs after generator ``k`` trips: the others
    pick up its output in proportion to their participation factors (the rule
    ``DCGrid.redispatch`` of the Lean library). Generators are
    ``(bus, output, participation, capacity)``."""
    den = sum(Fraction(a) for j, (_, _, a, _) in enumerate(generators) if j != k)
    if den == 0:
        raise ValueError(f"generator {k}: the other generators have zero total participation")
    lost = Fraction(generators[k][1])
    post = [Fraction(0) if j == k else Fraction(out) + Fraction(a) * (lost / den)
            for j, (_, out, a, _) in enumerate(generators)]
    inj = [Fraction(p) for p in grid.injections]
    for (bus, out, _, _), new in zip(generators, post):
        inj[bus] += new - Fraction(out)
    return inj, post


def generator_contingencies(grid: DCGrid, generators, emergency: Sequence[Fraction]) -> list[dict]:
    """Exact post-contingency angles for every single generator outage, or
    ``ValueError`` naming the first outage that overloads a line or a
    generator."""
    out = []
    for k in range(len(generators)):
        inj, post = redispatch(grid, generators, k)
        angles = dc_power_flow(DCGrid(grid.n, grid.lines, grid.slack, inj))
        for j, (u, v, b, _) in enumerate(grid.lines):
            f = b * (angles[u] - angles[v])
            if abs(f) > emergency[j]:
                raise ValueError(f"not N-1 secure: after the outage of generator {k}, line {j} "
                                 f"carries {float(f):+.3f} p.u. > emergency limit {float(emergency[j]):.3f}")
        for j, ((_, _, _, cap), new) in enumerate(zip(generators, post)):
            if j != k and new > cap:
                raise ValueError(f"not N-1 secure: after the outage of generator {k}, generator {j} "
                                 f"must produce {float(new):.3f} p.u. > capacity {float(cap):.3f}")
        out.append({"generator": k, "angles": [_rat(a) for a in angles]})
    return out


def dc_power_flow_certificate(grid: DCGrid, angles: Sequence[Fraction] | None = None,
                              n1: bool = False, emergency_factor: Fraction | int = 1,
                              generators=None) -> dict:
    """A ``dc-power-flow`` certificate with exact angles (solved here unless
    given). The checker also verifies that every line is within its limit.
    With ``n1=True`` it adds post-contingency states for every single line
    outage, checked against emergency limits ``emergency_factor × limit``,
    and, if ``generators`` ``(bus, output, participation, capacity)`` are
    given, for every single generator outage with redispatch (raises
    ``ValueError`` if the grid is not N−1 secure)."""
    if angles is None:
        angles = dc_power_flow(grid)
    cert = _dc_cert(grid, angles)
    if n1:
        emergency = [Fraction(emergency_factor) * f for *_, f in grid.lines]
        cert["emergencyLimits"] = [_rat(e) for e in emergency]
        cert["contingencies"] = n1_contingencies(grid, emergency)
        if generators:
            cert["generators"] = [{"bus": bus, "output": _rat(Fraction(o)), "participation":
                                   _rat(Fraction(a)), "capacity": _rat(Fraction(c))}
                                  for bus, o, a, c in generators]
            cert["generatorContingencies"] = generator_contingencies(grid, generators, emergency)
    return cert


def _dc_cert(grid: DCGrid, angles: Sequence[Fraction]) -> dict:
    return {
        "kind": "dc-power-flow",
        "lines": [{"u": u, "v": v, "susceptance": _rat(b), "limit": _rat(f)}
                  for u, v, b, f in grid.lines],
        "slack": grid.slack,
        "injections": [_rat(Fraction(p)) for p in grid.injections],
        "angles": [_rat(a) for a in angles],
    }


# ---------------------------------------------------------------------------
# Natural frequencies (kind = "vibration-frequency")
# ---------------------------------------------------------------------------

def _positive_definite(M: Sequence[Sequence[Fraction]]) -> bool:
    try:
        ldl(M)
        return True
    except ValueError:
        return False


def frequency_certificate(M: Sequence[Sequence[Fraction | int | str]],
                          K: Sequence[Sequence[Fraction | int | str]],
                          lam: Fraction | None = None, digits: int = 4,
                          trial_iterations: int = 0) -> dict:
    """A ``vibration-frequency`` certificate: every ``ω²`` of ``M ẍ + K x = 0``
    is at least ``λ``.

    By default ``λ`` is found by bisection: ``K − λ M`` is positive definite
    exactly when its ``LDLᵀ`` pivots are positive (Sylvester's law of
    inertia), so no eigenvalue solver is needed. The result is rounded down
    to ``digits`` significant digits. ``ε = 1/(2·trace M⁻¹)``. With
    ``trial_iterations > 0`` it adds a trial vector from inverse iteration, whose
    Rayleigh quotient bounds the smallest ``ω²`` from above (two-sided bound on
    the fundamental period)."""
    M, K = _frac_matrix(M), _frac_matrix(K)
    n = len(M)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    shifted = lambda l: [[K[i][j] - l * M[i][j] for j in range(n)] for i in range(n)]
    if lam is None:
        if not _positive_definite(M) or not _positive_definite(K):
            raise ValueError("M and K must be positive definite")
        lo, hi = Fraction(0), min(K[i][i] / M[i][i] for i in range(n))  # Rayleigh quotient of e_i
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if _positive_definite(shifted(mid)) else (lo, mid)
        scale = 10 ** (digits - 1 - len(str(int(lo))) + 1) if lo >= 1 else 10 ** digits
        lam = Fraction(int(lo * scale), scale)
    Minv = inverse(M)
    eps = 1 / (2 * sum(Minv[i][i] for i in range(n)))
    try:
        L0, D0 = ldl([[M[i][j] - eps * I[i][j] for j in range(n)] for i in range(n)])
        L, D = ldl(shifted(Fraction(lam)))
    except ValueError as e:
        raise ValueError(f"no certificate for lambda = {lam}: {e}") from None
    m = lambda X: [[_rat(x) for x in row] for row in X]
    cert = {"kind": "vibration-frequency", "M": m(M), "K": m(K), "lambda": _rat(Fraction(lam)),
            "epsilon": _rat(eps), "L0": m(L0), "D0": [_rat(x) for x in D0],
            "L": m(L), "D": [_rat(x) for x in D]}
    if trial_iterations:
        # inverse iteration φ ← K⁻¹ M φ, rationalised: R(φ) bounds ω₁² from above
        Kinv = inverse(K)
        phi = [Fraction(1)] * n
        for _ in range(trial_iterations):
            phi = [sum(Kinv[i][k] * sum(M[k][j] * phi[j] for j in range(n)) for k in range(n))
                   for i in range(n)]
            top = max(abs(x) for x in phi)
            phi = [Fraction(x / top).limit_denominator(10**6) for x in phi]
        cert["trialVector"] = [_rat(x) for x in phi]
    return cert


def forced_response(M, C, K, F, omega) -> tuple[list[Fraction], list[Fraction]]:
    """Exact steady-state amplitudes ``a``, ``b`` of ``M ẍ + C ẋ + K x = F cos(Ω t)``,
    ``x(t) = a cos(Ω t) + b sin(Ω t)``: solves the ``2n × 2n`` real system
    ``[[K − Ω²M, ΩC], [−ΩC, K − Ω²M]] [a; b] = [F; 0]``."""
    M, C, K = _frac_matrix(M), _frac_matrix(C), _frac_matrix(K)
    F, w = [Fraction(f) for f in F], Fraction(omega)
    n = len(M)
    D = [[K[i][j] - w * w * M[i][j] for j in range(n)] for i in range(n)]
    big = [D[i] + [w * C[i][j] for j in range(n)] for i in range(n)] + \
          [[-w * C[i][j] for j in range(n)] + D[i] for i in range(n)]
    sol = gauss_solve(big, F + [Fraction(0)] * n)
    return sol[:n], sol[n:]


def forced_vibration_certificate(M, C, K, F, omega, limits) -> dict:
    """A ``forced-vibration`` certificate: exact steady-state amplitudes and the
    required bound ``limits[i]`` on every displacement amplitude. Raises
    ``ValueError`` if a limit is exceeded."""
    a, b = forced_response(M, C, K, F, omega)
    limits = [Fraction(x) for x in limits]
    for i, (ai, bi, li) in enumerate(zip(a, b, limits)):
        if ai * ai + bi * bi > li * li:
            raise ValueError(f"degree of freedom {i}: amplitude {float((ai*ai + bi*bi) ** 0.5):.3e} "
                             f"exceeds the limit {float(li):.3e}")
    m = lambda X: [[_rat(x) for x in row] for row in _frac_matrix(X)]
    v = lambda xs: [_rat(Fraction(x)) for x in xs]
    return {"kind": "forced-vibration", "M": m(M), "C": m(C), "K": m(K), "F": v(F),
            "omega": _rat(Fraction(omega)), "a": v(a), "b": v(b), "amplitudeLimits": v(limits)}


def first_order_matrix(M, C, K) -> tuple[Mat, Mat]:
    """``M⁻¹`` (exact) and ``A = [[0, I], [−M⁻¹K, −M⁻¹C]]`` for the state ``(x, ẋ)``."""
    M, C, K = _frac_matrix(M), _frac_matrix(C), _frac_matrix(K)
    n = len(M)
    Minv = inverse(M)
    MK, MC = _matmul(Minv, K), _matmul(Minv, C)
    A = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        A[i][n + i] = Fraction(1)
        for j in range(n):
            A[n + i][j] = -MK[i][j]
            A[n + i][n + j] = -MC[i][j]
    return Minv, A


def vibration_decay_certificate(M, C, K) -> dict:
    """A ``vibration-decay`` certificate: a continuous-time Lyapunov certificate
    (``ct_lyapunov_certificate``) for the first-order form of
    ``M ẍ + C ẋ + K x = 0``, with the energy weighting ``Q = blockdiag(K, M)`` and
    the largest certifiable ``α`` for that ``P``. Raises ``ValueError`` without
    damping (no decay)."""
    Minv, A = first_order_matrix(M, C, K)
    Kf, Mf = _frac_matrix(K), _frac_matrix(M)
    n = len(Mf)
    Q = [[(Kf[i][j] if i < n and j < n else Mf[i - n][j - n] if i >= n and j >= n else Fraction(0))
          for j in range(2 * n)] for i in range(2 * n)]          # energy weighting
    ct = ct_lyapunov_certificate(A, Q=Q, maximize_alpha=True)
    m = lambda X: [[_rat(x) for x in row] for row in _frac_matrix(X)]
    return {"kind": "vibration-decay", "M": m(M), "C": m(C), "K": m(K), "Minv": m(Minv),
            **{k: ct[k] for k in ("P", "epsilon", "alpha", "L1", "D1", "L2", "D2")}}


# ---------------------------------------------------------------------------
# Static equilibrium of wrench systems (kind = "static-equilibrium")
# ---------------------------------------------------------------------------

def _cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def equilibrium_residuals(wrenches) -> tuple[list[Fraction], list[Fraction]]:
    """Exact ``Σ F`` and ``Σ (p × F + M)`` about the origin of
    ``(point, force, moment)`` triples."""
    F = [Fraction(0)] * 3
    M = [Fraction(0)] * 3
    for p, f, m in wrenches:
        p, f, m = ([Fraction(x) for x in v] for v in (p, f, m))
        c = _cross(p, f)
        F = [F[k] + f[k] for k in range(3)]
        M = [M[k] + c[k] + m[k] for k in range(3)]
    return F, M


def _round_up(x: Fraction, step: Fraction) -> Fraction:
    return -((-x) // step) * step if x > 0 else Fraction(0)


def static_equilibrium_certificate(applied, reactions, force_tolerance=None,
                                   moment_tolerance=None, step=Fraction(1, 10**9)) -> dict:
    """A ``static-equilibrium`` certificate for applied wrenches and reactions,
    each ``(point, force, moment)`` with floats or fractions (floats are
    converted **exactly**). Tolerances default to the actual residuals rounded
    up to ``step``; given tolerances are checked here first."""
    ws = list(applied) + list(reactions)
    F, M = equilibrium_residuals(ws)
    rf, rm = max(abs(x) for x in F), max(abs(x) for x in M)
    tf = Fraction(force_tolerance) if force_tolerance is not None else _round_up(rf, step)
    tm = Fraction(moment_tolerance) if moment_tolerance is not None else _round_up(rm, step)
    if rf > tf or rm > tm:
        raise ValueError(f"not in equilibrium: |ΣF| = {float(rf):.3e} (tolerance {float(tf):.3e}), "
                         f"|ΣM| = {float(rm):.3e} (tolerance {float(tm):.3e})")
    w = lambda p, f, m: {"point": [_rat(Fraction(x)) for x in p], "force": [_rat(Fraction(x)) for x in f],
                         "moment": [_rat(Fraction(x)) for x in m]}
    return {"kind": "static-equilibrium", "applied": [w(*a) for a in applied],
            "reactions": [w(*r) for r in reactions],
            "forceTolerance": _rat(tf), "momentTolerance": _rat(tm)}


# ---------------------------------------------------------------------------
# Bounds of the multiplication factor (kind = "k-eff-bounds")
# ---------------------------------------------------------------------------

def _solve_float(A, b):
    """Gaussian elimination with partial pivoting (floats)."""
    n = len(A)
    M = [list(map(float, row)) + [float(b[i])] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n + 1):
                M[r][k] -= f * M[c][k]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (M[i][n] - sum(M[i][k] * x[k] for k in range(i + 1, n))) / M[i][i]
    return x


def k_eff_certificate(loss, production, iterations: int = 300,
                      step=Fraction(1, 10**6), digits: int = 10**9) -> dict:
    """A ``k-eff-bounds`` certificate for ``F φ = k M φ`` with loss matrix ``M`` and
    production matrix ``F`` (fractions). The importance comes from a floating-point
    power iteration on the transposed problem; the bracket is then computed exactly
    from it and rounded outwards to ``step``."""
    n = len(loss)
    M = [[Fraction(x) for x in row] for row in loss]
    F = [[Fraction(x) for x in row] for row in production]
    Mt = [[M[i][j] for i in range(n)] for j in range(n)]
    w = [1.0] * n
    for _ in range(iterations):
        w = _solve_float(Mt, [sum(float(F[i][j]) * w[i] for i in range(n)) for j in range(n)])
        top = max(abs(x) for x in w)
        w = [x / top for x in w]
    v = [Fraction(round(x * digits), digits) for x in w]
    wm = [sum(v[i] * M[i][j] for i in range(n)) for j in range(n)]
    wf = [sum(v[i] * F[i][j] for i in range(n)) for j in range(n)]
    if min(wm) <= 0:
        raise ValueError("the weighted losses are not all positive: no bracket found")
    ratios = [f / m for f, m in zip(wf, wm)]
    mat = lambda A: [[_rat(x) for x in row] for row in A]
    return {"kind": "k-eff-bounds", "loss": mat(M), "production": mat(F),
            "importance": [_rat(x) for x in v],
            "lower": _rat(min(ratios) // step * step),
            "upper": _rat(-(-max(ratios) // step) * step)}


# ---------------------------------------------------------------------------
# Validation of a criticality code (kind = "k-eff-validation"), core cooling
# ---------------------------------------------------------------------------

def k_eff_validation_certificate(code, benchmarks, application) -> dict:
    """A ``k-eff-validation`` certificate. ``code`` is ``(program, library)``;
    ``benchmarks`` are ``(measured, uncertainty, calculated, parameters)``;
    ``application`` is ``(code, parameters, calculated, uncertainty, margin)``;
    parameters are dictionaries. The checker refuses an application whose
    parameters are outside the benchmarks: nothing is checked here."""
    q = lambda x: _rat(Fraction(x))
    par = lambda d: [{"name": n, "value": q(v)} for n, v in d.items()]
    used, params, calc, unc, margin = application
    return {"kind": "k-eff-validation", "program": code[0], "library": code[1],
            "benchmarks": [{"measured": q(m), "uncertainty": q(u), "calculated": q(c),
                            "parameters": par(d)} for m, u, c, d in benchmarks],
            "application": {"program": used[0], "library": used[1], "parameters": par(params),
                            "calculated": q(calc), "uncertainty": q(unc), "margin": q(margin)}}


def core_cooling_certificate(cladding, oxidation, hydrogen, *, country: str, law: str) -> dict:
    """A ``core-cooling`` certificate: peak cladding temperature in °C, oxidation
    and hydrogen as fractions, against a regulation of a country (ISO 3166-1)."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "core-cooling", "country": country, "law": law, "cladding": q(cladding),
            "oxidation": q(oxidation), "hydrogen": q(hydrogen)}


# ---------------------------------------------------------------------------
# Electric circuits (kind = "circuit")
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Branch:
    """A branch from node ``u`` to node ``v``: resistance ``r > 0``, reactance ``x``, voltage
    source ``(real, imaginary)`` pushing current from ``u`` to ``v``, limit of the current."""

    u: int
    v: int
    r: Fraction
    limit: Fraction
    x: Fraction = Fraction(0)
    source: tuple = (0, 0)


def circuit_certificate(branches: Sequence[Branch], voltage_limits: Sequence, ground: int = 0,
                        injections: dict | None = None) -> dict:
    """A ``circuit`` certificate, solved exactly. ``voltage_limits`` has one entry per node;
    ``injections`` maps a node to ``(real, imaginary)`` current fed in, which leaves at the
    ground. Values are peak values. In direct current leave reactances and imaginary parts out."""
    n = len(voltage_limits)
    J = [[Fraction(0), Fraction(0)] for _ in range(n)]
    for i, (a, b) in (injections or {}).items():
        for k, val in enumerate((Fraction(a), Fraction(b))):
            J[i][k] += val
            J[ground][k] -= val
    # Real and imaginary parts of the node equations: unknowns v_re[i], v_im[i].
    A = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    rhs = [J[i // 2][i % 2] for i in range(2 * n)]
    adm = []
    for b in branches:
        r, x = Fraction(b.r), Fraction(b.x)
        if r <= 0:
            raise ValueError(f"branch {b.u}-{b.v}: the resistance must be positive")
        z = r * r + x * x
        g, s = r / z, -x / z
        er, ei = Fraction(b.source[0]), Fraction(b.source[1])
        adm.append((g, s, er, ei))
        for node, sign in ((b.u, 1), (b.v, -1)):
            for other, t in ((b.u, sign), (b.v, -sign)):
                A[2 * node][2 * other] += t * g
                A[2 * node][2 * other + 1] -= t * s
                A[2 * node + 1][2 * other] += t * s
                A[2 * node + 1][2 * other + 1] += t * g
            rhs[2 * node] -= sign * (g * er - s * ei)
            rhs[2 * node + 1] -= sign * (s * er + g * ei)
    free = [d for d in range(2 * n) if d // 2 != ground]
    sol = gauss_solve([[A[r][c] for c in free] for r in free], [rhs[r] for r in free])
    V = [Fraction(0)] * (2 * n)
    for d, val in zip(free, sol):
        V[d] = val
    q = lambda val: _rat(Fraction(val))
    out = []
    for b, (g, s, er, ei) in zip(branches, adm):
        dr = V[2 * b.u] - V[2 * b.v] + er
        di = V[2 * b.u + 1] - V[2 * b.v + 1] + ei
        out.append({"u": b.u, "v": b.v, "r": q(b.r), "x": q(b.x), "eRe": q(er), "eIm": q(ei),
                    "iRe": q(g * dr - s * di), "iIm": q(s * dr + g * di), "limit": q(b.limit)})
    return {"kind": "circuit", "ground": ground, "branches": out,
            "nodes": [{"jRe": q(J[i][0]), "jIm": q(J[i][1]), "vRe": q(V[2 * i]),
                       "vIm": q(V[2 * i + 1]), "limit": q(voltage_limits[i])}
                      for i in range(n)]}


# ---------------------------------------------------------------------------
# Beams and plane frames (kinds "beam" and "frame")
# ---------------------------------------------------------------------------

def beam_certificate(support, *, span, modulus, inertia, fibre, stress, deflection,
                     uniform=0, point=0) -> dict:
    """A ``beam`` certificate, in consistent units. ``support`` is ``"simple"`` (two
    supports, ``point`` at mid span) or ``"cantilever"`` (``point`` at the free end).
    ``fibre`` is the distance from the axis to the farthest fibre; ``stress`` and
    ``deflection`` are limits."""
    data = {"span": span, "uniform": uniform, "point": point, "modulus": modulus,
            "inertia": inertia, "fibre": fibre, "stress": stress, "deflection": deflection}
    return {"kind": "beam", "support": support,
            **{k: _rat(Fraction(x)) for k, x in data.items()}}


@dataclass(frozen=True)
class FrameMember:
    """A straight member from node ``u`` to node ``v``: stiffnesses ``ea`` and ``ei``, and
    strengths in axial force, shear and bending."""

    u: int
    v: int
    ea: Fraction
    ei: Fraction
    axial: Fraction
    shear: Fraction
    bending: Fraction


def _root_up(x: Fraction, digits: int = 9) -> Fraction:
    """A fraction at least the square root of ``x >= 0``, and close to it."""
    s = 10 ** digits
    n = x.numerator * x.denominator * s * s
    r = math.isqrt(n)
    return Fraction(r if r * r == n else r + 1, x.denominator * s)


def frame_certificate(coords, members: Sequence[FrameMember], loads: dict, supports: dict) -> dict:
    """A ``frame`` certificate. ``loads`` maps a node to ``(horizontal, vertical,
    anticlockwise moment)`` and ``supports`` maps a node to three flags (horizontal,
    vertical, rotation). The elastic state is computed with lengths rounded to fractions;
    equilibrium is exact whatever the rounding. Strength is checked by Lean, not here."""
    xy = [(Fraction(x), Fraction(y)) for x, y in coords]
    ndof = 3 * len(xy)
    P = [Fraction(0)] * ndof
    for i, row in loads.items():
        for k, x in enumerate(row):
            P[3 * i + k] = Fraction(x)
    fixed = {3 * i + k for i, flags in supports.items() for k in range(3) if flags[k]}
    free = [d for d in range(ndof) if d not in fixed]
    K = [[Fraction(0)] * ndof for _ in range(ndof)]
    parts = []
    for mb in members:
        dx, dy = xy[mb.v][0] - xy[mb.u][0], xy[mb.v][1] - xy[mb.u][1]
        l2 = dx * dx + dy * dy
        if l2 == 0:
            raise ValueError(f"member {mb.u}-{mb.v} has no length")
        ln = _root_up(l2)
        # Forces at the two ends, from a = fx dx + fy dy and the two end moments.
        fx, fy = [dx / l2, -dy / l2, -dy / l2], [dy / l2, dx / l2, dx / l2]
        B = [fx, fy, [0, 1, 0], [-t for t in fx], [-t for t in fy], [0, 0, 1]]
        ea, ei = Fraction(mb.ea), Fraction(mb.ei)
        k = [[ea * ln, 0, 0], [0, 4 * ei / ln, 2 * ei / ln], [0, 2 * ei / ln, 4 * ei / ln]]
        kb = [[sum(k[a][c] * B[r][c] for c in range(3)) for r in range(6)] for a in range(3)]
        dofs = [3 * mb.u, 3 * mb.u + 1, 3 * mb.u + 2, 3 * mb.v, 3 * mb.v + 1, 3 * mb.v + 2]
        for r in range(6):
            for c in range(6):
                K[dofs[r]][dofs[c]] += sum(B[r][a] * kb[a][c] for a in range(3))
        parts.append((B, kb, dofs, l2))
    sol = gauss_solve([[K[r][c] for c in free] for r in free], [P[r] for r in free])
    U = [Fraction(0)] * ndof
    for d, x in zip(free, sol):
        U[d] = x
    total = [Fraction(0)] * ndof
    out = []
    for mb, (B, kb, dofs, l2) in zip(members, parts):
        q = [sum(kb[a][c] * U[dofs[c]] for c in range(6)) for a in range(3)]
        end = [sum(B[r][a] * q[a] for a in range(3)) for r in range(6)]
        for d, x in zip(dofs, end):
            total[d] += x
        data = {"fx": end[0], "fy": end[1], "ms": end[2], "me": end[5], "axial": mb.axial,
                "shear": mb.shear, "bending": mb.bending, "bound": _root_up(q[0] ** 2 / l2)}
        out.append({"u": mb.u, "v": mb.v, **{n: _rat(Fraction(x)) for n, x in data.items()}})
    rows = lambda v: [[_rat(v[3 * i + k]) for k in range(3)] for i in range(len(xy))]
    react = [total[d] - P[d] if d in fixed else Fraction(0) for d in range(ndof)]
    return {"kind": "frame", "coords": [[_rat(x), _rat(y)] for x, y in xy], "loads": rows(P),
            "reactions": rows(react),
            "supports": [{"node": i, "restrained": [bool(f) for f in flags]}
                         for i, flags in supports.items()],
            "members": out}


# ---------------------------------------------------------------------------
# Steam generator, containment, nuclear pressure equipment
# ---------------------------------------------------------------------------

def _parameters(d) -> list:
    return [{"name": n, "value": _rat(Fraction(v))} for n, v in d.items()]


def steam_generator_certificate(*, flow, conductance, hot, saturation, needed, tests,
                                conditions=None) -> dict:
    """A ``steam-generator`` certificate. ``tests`` is a list of dictionaries of
    parameters; each gives at least ``flow``, ``conductance``, ``hot`` and
    ``saturation``. The checker refuses a use outside the tests."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "steam-generator", "flow": q(flow), "conductance": q(conductance),
            "hot": q(hot), "saturation": q(saturation), "needed": q(needed),
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def containment_certificate(*, volume, air_pressure, air_temperature, steam_constant, steam,
                            temperature, design, tests, conditions=None) -> dict:
    """A ``containment`` certificate, in SI units. ``tests`` is a list of dictionaries
    of parameters; each gives at least ``volume`` and ``steam``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "containment", "volume": q(volume), "airPressure": q(air_pressure),
            "airTemperature": q(air_temperature), "steamConstant": q(steam_constant),
            "steam": q(steam), "temperature": q(temperature), "design": q(design),
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def nuclear_steel_certificate(elongation, impact, strength, *, country: str, law: str) -> dict:
    """A ``nuclear-steel`` certificate: elongation (fraction), impact energy (J) and
    tensile strength (MPa) against a rule of a country."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "nuclear-steel", "country": country, "law": law,
            "elongation": q(elongation), "impact": q(impact), "strength": q(strength)}


def main_circuit_certificate(*, country: str, law: str, design, allowed, reached2, reached3,
                             reached3_degraded, test, years, flaws) -> dict:
    """A ``main-circuit`` certificate. ``flaws`` maps ``tearing2``, ``tearing3``,
    ``unstable2``, ``unstable3`` and ``unstable4`` to load factors."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "main-circuit", "country": country, "law": law, "design": q(design),
            "allowed": q(allowed), "reached2": q(reached2), "reached3": q(reached3),
            "reached3Degraded": q(reached3_degraded), "test": q(test), "years": q(years),
            "flaws": {n: q(v) for n, v in flaws.items()}}


# ---------------------------------------------------------------------------
# Pumps and heat exchangers
# ---------------------------------------------------------------------------

def pump_bracket(*, shutoff, fall, static, loss, curve_error=0, pipe_error=0, digits: int = 6
                 ) -> tuple[Fraction, Fraction]:
    """A bracket of the flow where the pump curve ``shutoff - fall Q²`` meets the pipes
    ``static + loss Q²``, errors included, rounded outwards."""
    shutoff, fall, static, loss = (Fraction(x) for x in (shutoff, fall, static, loss))
    err = Fraction(curve_error) + Fraction(pipe_error)
    if fall + loss <= 0:
        raise ValueError("fall and loss must not both be zero")
    low = (shutoff - static - err) / (fall + loss)
    if low <= 0:
        raise ValueError("the pump may give no flow")
    s = 10 ** digits
    lo = Fraction(math.isqrt(low.numerator * s * s // low.denominator), s)
    return lo, _root_up((shutoff - static + err) / (fall + loss), digits)


def pump_certificate(*, shutoff, fall, curve_error, static, loss, pipe_error, suction,
                     suction_loss, required, margin, weight, efficiency, motor, tests,
                     bracket=None, conditions=None) -> dict:
    """A ``pump`` certificate, in consistent units (heads in length of fluid). ``tests`` is a
    list of dictionaries of parameters; each gives at least ``flow``. The checker refuses a
    flow outside the tests. ``bracket`` is computed when not given."""
    lo, hi = bracket or pump_bracket(shutoff=shutoff, fall=fall, static=static, loss=loss,
                                     curve_error=curve_error, pipe_error=pipe_error)
    data = {"shutoff": shutoff, "fall": fall, "curveError": curve_error, "static": static,
            "loss": loss, "pipeError": pipe_error, "suction": suction,
            "suctionLoss": suction_loss, "required": required, "margin": margin,
            "weight": weight, "efficiency": efficiency, "motor": motor, "lo": lo, "hi": hi}
    return {"kind": "pump", **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def pipe_loss_certificate(*, friction, length, diameter, roughness, speed, viscosity, gravity,
                          allowed, tests, conditions=None) -> dict:
    """A ``pipe-loss`` certificate, in consistent units. ``friction`` is an upper bound of the
    Darcy friction factor, found by the tests; each test gives at least ``reynolds`` and
    ``roughness`` (relative). The checker refuses a pipe outside the tests."""
    data = {"friction": friction, "length": length, "diameter": diameter, "roughness": roughness,
            "speed": speed, "viscosity": viscosity, "gravity": gravity, "allowed": allowed}
    return {"kind": "pipe-loss", **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


def ac_grid_certificate(buses, lines, *, tolerance, low, high) -> dict:
    """An ``ac-grid`` certificate. ``buses`` is a list of ``(re, im, power)``, with ``power`` either
    ``(active, reactive)`` or ``None`` when it is free; ``lines`` one of ``(u, v, r, x, limit)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "ac-grid", "tolerance": q(tolerance), "low": q(low), "high": q(high),
            "buses": [{"re": q(e), "im": q(f), "active": q(p[0] if p else 0),
                       "reactive": q(p[1] if p else 0), "free": p is None} for e, f, p in buses],
            "lines": [{"u": u, "v": v, "r": q(r), "x": q(x), "limit": q(m)}
                      for u, v, r, x, m in lines]}


def spring_certificate(*, force, coil, wire, turns, modulus, correction, allowed, room) -> dict:
    """A ``spring`` certificate, in consistent units."""
    data = {"force": force, "coil": coil, "wire": wire, "turns": turns, "modulus": modulus,
            "correction": correction, "allowed": allowed, "room": room}
    return {"kind": "spring", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def joint_group_certificate(pieces, *, fx, fy, moment, allowed) -> dict:
    """A ``joint-group`` certificate. ``pieces`` is a list of ``(area, x, y)`` in any axes: positions
    are moved to the centre, where the load acts. No standard is checked."""
    p = [tuple(Fraction(v) for v in piece) for piece in pieces]
    total = sum(a for a, _, _ in p)
    cx, cy = sum(a * x for a, x, _ in p) / total, sum(a * y for a, _, y in p) / total
    q = lambda x: _rat(Fraction(x))
    return {"kind": "joint-group", "pieces": [{"area": q(a), "x": q(x - cx), "y": q(y - cy)}
                                              for a, x, y in p],
            "fx": q(fx), "fy": q(fy), "moment": q(moment), "allowed": q(allowed)}


def pid_certificate(*, mass, damping, stiffness, kp, ki, kd) -> dict:
    """A ``pid`` certificate; ``mass`` is ``(smallest, largest)``."""
    data = {"massLow": mass[0], "massHigh": mass[1], "damping": damping, "stiffness": stiffness,
            "kp": kp, "ki": ki, "kd": kd}
    return {"kind": "pid", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def chemical_equilibrium_certificate(start, reactant, product, *, constant, bracket=None,
                                     bits: int = 20) -> dict:
    """A ``chemical-equilibrium`` certificate. The bracket is found by halving ``bits`` times, between the
    start and the end of the reaction, unless it is given."""
    s, k = [Fraction(x) for x in start], Fraction(constant)

    def residual(x):
        p, r = Fraction(1), k
        for c, u, v in zip(s, reactant, product):
            p, r = p * (c + (v - u) * x) ** v, r * (c + (v - u) * x) ** u
        return p - r

    lo, hi = bracket if bracket else (Fraction(0), min(c / u for c, u in zip(s, reactant) if u))
    for _ in range(0 if bracket else bits):
        mid = (lo + hi) / 2
        if residual(mid) < 0:
            lo = mid
        else:
            hi = mid
    q = lambda x: _rat(Fraction(x))
    return {"kind": "chemical-equilibrium", "start": [q(x) for x in s], "reactant": list(reactant),
            "product": list(product), "constant": q(k), "lo": q(lo), "hi": q(hi)}


def column_certificate(*, volatility, reflux, feed, top, share, above: int, stages: int) -> dict:
    """A ``column`` certificate: ``above`` of the ``stages`` are above the feed."""
    data = {"volatility": volatility, "reflux": reflux, "feed": feed, "top": top, "share": share}
    return {"kind": "column", **{k: _rat(Fraction(x)) for k, x in data.items()}, "above": above,
            "stages": stages}


def bill_certificate(quantity, price, *, budget) -> dict:
    """A ``bill`` certificate: largest quantity and largest price of each item, and the budget."""
    return {"kind": "bill", "quantity": [_rat(Fraction(x)) for x in quantity],
            "price": [_rat(Fraction(x)) for x in price], "budget": _rat(Fraction(budget))}


def cables_certificate(*, resistivity, length, current, area, max_drop) -> dict:
    """A ``cables`` certificate: one entry per circuit (Ω mm²/m, m, A, mm², V)."""
    def v(xs):
        return [_rat(Fraction(x)) for x in xs]
    return {"kind": "cables", "resistivity": v(resistivity), "length": v(length),
            "current": v(current), "area": v(area), "maxDrop": v(max_drop)}


def pv_string_certificate(*, inverter_max, voc, beta, tref, tmin, modules) -> dict:
    """A ``pv-string`` certificate: V, V, 1/K, °C, °C and the number of modules in series."""
    return {"kind": "pv-string", "inverterMax": _rat(Fraction(inverter_max)),
            "voc": _rat(Fraction(voc)), "beta": _rat(Fraction(beta)), "tref": _rat(Fraction(tref)),
            "tmin": _rat(Fraction(tmin)), "modules": int(modules)}


def erlang_certificate(*, traffic, lines, target) -> dict:
    """An ``erlang`` certificate: traffic (erlangs), number of lines, largest blocked share."""
    return {"kind": "erlang", "traffic": _rat(Fraction(traffic)), "lines": int(lines),
            "target": _rat(Fraction(target))}


def clash_certificate(boxes, clashes) -> dict:
    """A ``clash`` certificate: boxes as ``(lo, hi)`` corners and the list of clashing pairs."""
    return {"kind": "clash", "lo": [[_rat(Fraction(x)) for x in lo] for lo, _ in boxes],
            "hi": [[_rat(Fraction(x)) for x in hi] for _, hi in boxes],
            "clashes": [[int(a), int(b)] for a, b in clashes]}


def fibre_certificate(*, power, attenuation, length, losses, sensitivity, margin) -> dict:
    """A ``fibre`` certificate (dBm, dB/km, km, dB, dBm, dB)."""
    return {"kind": "fibre", "power": _rat(Fraction(power)), "attenuation": _rat(Fraction(attenuation)), "length": _rat(Fraction(length)), "losses": _rat(Fraction(losses)), "sensitivity": _rat(Fraction(sensitivity)), "margin": _rat(Fraction(margin))}


def joists_certificate(*, load, span, modulus, inertia, ratio) -> dict:
    """A ``joists`` certificate (N/m, m, Pa, m⁴, ratio)."""
    return {"kind": "joists", "load": [_rat(Fraction(x)) for x in load], "span": [_rat(Fraction(x)) for x in span], "modulus": [_rat(Fraction(x)) for x in modulus], "inertia": [_rat(Fraction(x)) for x in inertia], "ratio": [_rat(Fraction(x)) for x in ratio]}


def reverberation_certificate(*, volume, coefficient, area, max_time) -> dict:
    """A ``reverberation`` certificate (m³, 0 to 1, m², s)."""
    return {"kind": "reverberation", "volume": _rat(Fraction(volume)), "coefficient": [_rat(Fraction(x)) for x in coefficient], "area": [_rat(Fraction(x)) for x in area], "maxTime": _rat(Fraction(max_time))}


def vessel_certificate(*, pressure, radius, thickness, ratio, allowable) -> dict:
    """A ``vessel`` certificate (consistent units, e.g. MPa, mm, mm, ratio, MPa)."""
    return {"kind": "vessel", "pressure": _rat(Fraction(pressure)), "radius": _rat(Fraction(radius)), "thickness": _rat(Fraction(thickness)), "ratio": _rat(Fraction(ratio)), "allowable": _rat(Fraction(allowable))}


def retaining_wall_certificate(*, k, soil, height, weight, arm, friction, factor) -> dict:
    """A ``retaining-wall`` certificate (-, kN/m³, m, kN, m, -, -)."""
    return {"kind": "retaining-wall", "k": _rat(Fraction(k)), "soil": _rat(Fraction(soil)), "height": _rat(Fraction(height)), "weight": _rat(Fraction(weight)), "arm": _rat(Fraction(arm)), "friction": _rat(Fraction(friction)), "factor": _rat(Fraction(factor))}


def crack_certificate(*, shape, stress, size, toughness) -> dict:
    """A ``crack`` certificate (-, MPa, m, MPa √m)."""
    return {"kind": "crack", "shape": _rat(Fraction(shape)), "stress": _rat(Fraction(stress)), "size": _rat(Fraction(size)), "toughness": _rat(Fraction(toughness))}


def bearing_certificate(*, rating, exponent, turns, load, max_damage) -> dict:
    """A ``bearing`` certificate (kN, whole exponent, millions of turns, kN, share)."""
    return {"kind": "bearing", "rating": _rat(Fraction(rating)), "exponent": int(exponent), "turns": [_rat(Fraction(x)) for x in turns], "load": [_rat(Fraction(x)) for x in load], "maxDamage": _rat(Fraction(max_damage))}


def weight_balance_certificate(*, mass, arm, forward, aft, max_mass) -> dict:
    """A ``weight-balance`` certificate (kg, m, m, m, kg)."""
    return {"kind": "weight-balance", "mass": [_rat(Fraction(x)) for x in mass], "arm": [_rat(Fraction(x)) for x in arm], "forward": _rat(Fraction(forward)), "aft": _rat(Fraction(aft)), "maxMass": _rat(Fraction(max_mass))}


def hazard_certificate(*, conc, rfd, intake, frequency, duration, body_weight, averaging) -> dict:
    """A ``hazard`` certificate (consistent units, see the format guide)."""
    return {"kind": "hazard", "conc": [_rat(Fraction(x)) for x in conc], "rfd": [_rat(Fraction(x)) for x in rfd], "intake": _rat(Fraction(intake)), "frequency": _rat(Fraction(frequency)), "duration": _rat(Fraction(duration)), "bodyWeight": _rat(Fraction(body_weight)), "averaging": _rat(Fraction(averaging))}


def parcel_area_certificate(*, x, y, area) -> dict:
    """A ``parcel-area`` certificate (m, m, m²)."""
    return {"kind": "parcel-area", "x": [_rat(Fraction(x)) for x in x], "y": [_rat(Fraction(x)) for x in y], "area": _rat(Fraction(area))}


def ald_certificate(*, target, growth, cycles) -> dict:
    """A ``ald`` certificate (nm, nm per cycle, cycles)."""
    return {"kind": "ald", "target": _rat(Fraction(target)), "growth": _rat(Fraction(growth)), "cycles": int(cycles)}


def irrigation_certificate(*, kc, et0, rain, efficiency, applied) -> dict:
    """A ``irrigation`` certificate (-, mm, mm, 0 to 1, mm)."""
    return {"kind": "irrigation", "kc": _rat(Fraction(kc)), "et0": _rat(Fraction(et0)), "rain": _rat(Fraction(rain)), "efficiency": _rat(Fraction(efficiency)), "applied": _rat(Fraction(applied))}


def aeration_certificate(*, kla, saturation, uptake, minimum) -> dict:
    """A ``aeration`` certificate (1/h, mg/L, mg/(L h), mg/L)."""
    return {"kind": "aeration", "kla": _rat(Fraction(kla)), "saturation": _rat(Fraction(saturation)), "uptake": _rat(Fraction(uptake)), "minimum": _rat(Fraction(minimum))}


def remediation_certificate(*, start, target, rate, time) -> dict:
    """A ``remediation`` certificate (mg/kg, mg/kg, 1/day, days)."""
    return {"kind": "remediation", "start": _rat(Fraction(start)), "target": _rat(Fraction(target)), "rate": _rat(Fraction(rate)), "time": _rat(Fraction(time))}


def following_certificate(*, speed, reaction, leader_braking, follower_braking, gap) -> dict:
    """A ``following`` certificate (m/s, s, m/s², m/s², m)."""
    return {"kind": "following", "speed": _rat(Fraction(speed)), "reaction": _rat(Fraction(reaction)), "leaderBraking": _rat(Fraction(leader_braking)), "followerBraking": _rat(Fraction(follower_braking)), "gap": _rat(Fraction(gap))}


def ramp_certificate(*, rise, run, max_slope) -> dict:
    """A ``ramp`` certificate (m, m, rise over run)."""
    return {"kind": "ramp", "rise": _rat(Fraction(rise)), "run": _rat(Fraction(run)), "maxSlope": _rat(Fraction(max_slope))}


def capacity_certificate(*, capacity, demand) -> dict:
    """A ``capacity`` certificate (any unit, the same for capacity and demand of an item)."""
    return {"kind": "capacity", "capacity": [_rat(Fraction(x)) for x in capacity], "demand": [_rat(Fraction(x)) for x in demand]}


def draught_certificate(*, draught, density, lowest_density, max_draught) -> dict:
    """A ``draught`` certificate (m, kg/m³, kg/m³, m)."""
    return {"kind": "draught", "draught": _rat(Fraction(draught)), "density": _rat(Fraction(density)), "lowestDensity": _rat(Fraction(lowest_density)), "maxDraught": _rat(Fraction(max_draught))}


def loan_certificate(*, amount, rate, periods, payment) -> dict:
    """A ``loan`` certificate (money, rate per period, periods, money)."""
    return {"kind": "loan", "amount": _rat(Fraction(amount)), "rate": _rat(Fraction(rate)), "periods": int(periods), "payment": _rat(Fraction(payment))}


def traverse_certificate(*, legs, lengths, corrected) -> dict:
    """A ``traverse`` certificate (m)."""
    return {"kind": "traverse", "legs": [_rat(Fraction(x)) for x in legs], "lengths": [_rat(Fraction(x)) for x in lengths], "corrected": [_rat(Fraction(x)) for x in corrected]}


def runoff_certificate(*, coefficient, area, limit) -> dict:
    """A ``runoff`` certificate (no unit, m², no unit)."""
    return {"kind": "runoff", "coefficient": [_rat(Fraction(x)) for x in coefficient], "area": [_rat(Fraction(x)) for x in area], "limit": _rat(Fraction(limit))}


def compost_certificate(*, mass, carbon, nitrogen, low, high) -> dict:
    """A ``compost`` certificate (kg, fractions, ratios)."""
    return {"kind": "compost", "mass": [_rat(Fraction(x)) for x in mass], "carbon": [_rat(Fraction(x)) for x in carbon], "nitrogen": [_rat(Fraction(x)) for x in nitrogen], "low": _rat(Fraction(low)), "high": _rat(Fraction(high))}


def conveyor_certificate(*, density, area, speed, demand) -> dict:
    """A ``conveyor`` certificate (kg/m³, m², m/s, kg/s)."""
    return {"kind": "conveyor", "density": _rat(Fraction(density)), "area": _rat(Fraction(area)), "speed": _rat(Fraction(speed)), "demand": _rat(Fraction(demand))}


def torsion_box_certificate(*, torque, area, thickness, allowable) -> dict:
    """A ``torsion-box`` certificate (N·m, m², m, Pa)."""
    return {"kind": "torsion-box", "torque": _rat(Fraction(torque)), "area": _rat(Fraction(area)), "thickness": _rat(Fraction(thickness)), "allowable": _rat(Fraction(allowable))}


def pcr_certificate(*, initial, efficiency, cycles, target) -> dict:
    """A ``pcr`` certificate (copies, fraction, cycles, copies)."""
    return {"kind": "pcr", "initial": _rat(Fraction(initial)), "efficiency": _rat(Fraction(efficiency)), "cycles": int(cycles), "target": _rat(Fraction(target))}


def bragg_certificate(*, wavelength, index, thickness) -> dict:
    """A ``bragg`` certificate (nm, no unit, nm)."""
    return {"kind": "bragg", "wavelength": _rat(Fraction(wavelength)), "index": [_rat(Fraction(x)) for x in index], "thickness": [_rat(Fraction(x)) for x in thickness]}


def sprayer_certificate(*, flow, speed, width, max_rate) -> dict:
    """A ``sprayer`` certificate (m³/s, m/s, m, m³/m²)."""
    return {"kind": "sprayer", "flow": _rat(Fraction(flow)), "speed": _rat(Fraction(speed)), "width": _rat(Fraction(width)), "maxRate": _rat(Fraction(max_rate))}


def stall_certificate(*, weight, density, area, lift_coefficient, speed) -> dict:
    """A ``stall`` certificate (N, kg/m³, m², no unit, m/s)."""
    return {"kind": "stall", "weight": _rat(Fraction(weight)), "density": _rat(Fraction(density)), "area": _rat(Fraction(area)), "liftCoefficient": _rat(Fraction(lift_coefficient)), "speed": _rat(Fraction(speed))}


def sterilization_certificate(*, initial, reductions, target) -> dict:
    """A ``sterilization`` certificate (number, count, number)."""
    return {"kind": "sterilization", "initial": _rat(Fraction(initial)), "reductions": int(reductions), "target": _rat(Fraction(target))}


def deadweight_certificate(*, displacement, lightship, consumables, cargo) -> dict:
    """A ``deadweight`` certificate (t)."""
    return {"kind": "deadweight", "displacement": _rat(Fraction(displacement)), "lightship": _rat(Fraction(lightship)), "consumables": _rat(Fraction(consumables)), "cargo": _rat(Fraction(cargo))}


def grade_certificate(*, mass, gravity, rolling, grade, force) -> dict:
    """A ``grade`` certificate (kg, m/s², no unit, rise over run, N)."""
    return {"kind": "grade", "mass": _rat(Fraction(mass)), "gravity": _rat(Fraction(gravity)), "rolling": _rat(Fraction(rolling)), "grade": _rat(Fraction(grade)), "force": _rat(Fraction(force))}


def biogas_certificate(*, solids, methane_yield, heating_value, energy) -> dict:
    """A ``biogas`` certificate (kg, m³/kg, MJ/m³, MJ)."""
    return {"kind": "biogas", "solids": _rat(Fraction(solids)), "methaneYield": _rat(Fraction(methane_yield)), "heatingValue": _rat(Fraction(heating_value)), "energy": _rat(Fraction(energy))}


def contour_certificate(*, z1, z2, fraction, height) -> dict:
    """A ``contour`` certificate (m, m, no unit, m)."""
    return {"kind": "contour", "z1": _rat(Fraction(z1)), "z2": _rat(Fraction(z2)), "fraction": _rat(Fraction(fraction)), "height": _rat(Fraction(height))}


def break_even_certificate(*, price, variable_cost, fixed_cost, quantity) -> dict:
    """A ``break-even`` certificate (currency per unit, currency per unit, currency, units)."""
    return {"kind": "break-even", "price": _rat(Fraction(price)), "variableCost": _rat(Fraction(variable_cost)), "fixedCost": _rat(Fraction(fixed_cost)), "quantity": _rat(Fraction(quantity))}


def scaffold_certificate(*, surface, consumption, diffusivity, thickness) -> dict:
    """A ``scaffold`` certificate (mol/m³, mol/(m³·s), m²/s, m)."""
    return {"kind": "scaffold", "surface": _rat(Fraction(surface)), "consumption": _rat(Fraction(consumption)), "diffusivity": _rat(Fraction(diffusivity)), "thickness": _rat(Fraction(thickness))}


def thermal_shock_certificate(*, modulus, expansion, poisson, jump, strength) -> dict:
    """A ``thermal-shock`` certificate (Pa, 1/K, no unit, K, Pa)."""
    return {"kind": "thermal-shock", "modulus": _rat(Fraction(modulus)), "expansion": _rat(Fraction(expansion)), "poisson": _rat(Fraction(poisson)), "jump": _rat(Fraction(jump)), "strength": _rat(Fraction(strength))}


def motion_profile_certificate(*, distance, speed, acceleration, time) -> dict:
    """A ``motion-profile`` certificate (m, m/s, m/s², s)."""
    return {"kind": "motion-profile", "distance": _rat(Fraction(distance)), "speed": _rat(Fraction(speed)), "acceleration": _rat(Fraction(acceleration)), "time": _rat(Fraction(time))}


def divider_certificate(*, supply, r1_low, r1_high, r2_low, r2_high, low, high) -> dict:
    """A ``divider`` certificate (V, Ω, Ω, Ω, Ω, V, V)."""
    return {"kind": "divider", "supply": _rat(Fraction(supply)), "r1Low": _rat(Fraction(r1_low)), "r1High": _rat(Fraction(r1_high)), "r2Low": _rat(Fraction(r2_low)), "r2High": _rat(Fraction(r2_high)), "low": _rat(Fraction(low)), "high": _rat(Fraction(high))}


def recycling_certificate(*, recycled, generated, target) -> dict:
    """A ``recycling`` certificate (t, t, fraction)."""
    return {"kind": "recycling", "recycled": [_rat(Fraction(x)) for x in recycled], "generated": [_rat(Fraction(x)) for x in generated], "target": _rat(Fraction(target))}


def risk_reserve_certificate(*, probability, cost, reserve) -> dict:
    """A ``risk-reserve`` certificate (fraction, currency, currency)."""
    return {"kind": "risk-reserve", "probability": [_rat(Fraction(x)) for x in probability], "cost": [_rat(Fraction(x)) for x in cost], "reserve": _rat(Fraction(reserve))}


def landauer_certificate(*, quantum, transmission, required) -> dict:
    """A ``landauer`` certificate (S, no unit, S)."""
    return {"kind": "landauer", "quantum": _rat(Fraction(quantum)), "transmission": [_rat(Fraction(x)) for x in transmission], "required": _rat(Fraction(required))}


def linear_system_certificate(*, K, f, v, R=None, limit=None) -> dict:
    """A ``linear-system`` certificate (matrix, vectors; R and limit optional)."""
    cert = {"kind": "linear-system", "K": [[_rat(Fraction(x)) for x in row] for row in K], "f": [_rat(Fraction(x)) for x in f], "v": [_rat(Fraction(x)) for x in v]}
    if R is not None:
        cert["R"] = [[_rat(Fraction(x)) for x in row] for row in R]
    if limit is not None:
        cert["limit"] = [_rat(Fraction(x)) for x in limit]
    return cert


def plastic_collapse_certificate(*, A, capacity, p, factor, s, v, required) -> dict:
    """A ``plastic-collapse`` certificate (equilibrium matrix, forces, load pattern, factors)."""
    return {"kind": "plastic-collapse", "A": [[_rat(Fraction(x)) for x in row] for row in A], "capacity": [_rat(Fraction(x)) for x in capacity], "p": [_rat(Fraction(x)) for x in p], "factor": _rat(Fraction(factor)), "s": [_rat(Fraction(x)) for x in s], "v": [_rat(Fraction(x)) for x in v], "required": _rat(Fraction(required))}


def lp_optimal_certificate(*, A, b, c, x, y, gap) -> dict:
    """A ``lp-optimal`` certificate (matrix, vectors, cost gap)."""
    return {"kind": "lp-optimal", "A": [[_rat(Fraction(x)) for x in row] for row in A], "b": [_rat(Fraction(x)) for x in b], "c": [_rat(Fraction(x)) for x in c], "x": [_rat(Fraction(x)) for x in x], "y": [_rat(Fraction(x)) for x in y], "gap": _rat(Fraction(gap))}


def combinations_certificate(*, effects, low, high, capacity) -> dict:
    """A ``combinations`` certificate (effects × actions, factors, capacities)."""
    return {"kind": "combinations", "effects": [[_rat(Fraction(x)) for x in row] for row in effects], "low": [_rat(Fraction(x)) for x in low], "high": [_rat(Fraction(x)) for x in high], "capacity": [_rat(Fraction(x)) for x in capacity]}



class Formula:
    """A formula for ``robust`` certificates: build it with ``inp(i)``, numbers, + - * / ** -,
    ``sqrt``, ``exp``, ``log``, ``sin``, ``cos``, ``tan``, ``atan``, ``asin``, ``acos`` (radians),
    ``PI``, ``table`` and ``table2``."""

    def __init__(self, tree: dict) -> None:
        self.tree = tree

    @staticmethod
    def _w(x) -> "Formula":
        return x if isinstance(x, Formula) else Formula({"const": _rat(Fraction(x))})

    def _op(self, op: str, *args) -> "Formula":
        return Formula({"op": op, "args": [Formula._w(a).tree for a in args]})

    def __add__(self, o): return self._op("add", self, o)
    def __radd__(self, o): return self._op("add", o, self)
    def __sub__(self, o): return self._op("sub", self, o)
    def __rsub__(self, o): return self._op("sub", o, self)
    def __mul__(self, o): return self._op("mul", self, o)
    def __rmul__(self, o): return self._op("mul", o, self)
    def __truediv__(self, o): return self._op("div", self, o)
    def __rtruediv__(self, o): return self._op("div", o, self)
    def __neg__(self): return self._op("neg", self)

    def __pow__(self, n: int) -> "Formula":
        return Formula({"op": "pow", "args": [self.tree], "n": int(n)})


def sqrt(f) -> Formula:
    """Square root in a ``robust`` formula."""
    return Formula({"op": "sqrt", "args": [Formula._w(f).tree]})


def exp(f) -> Formula:
    """Exponential in a ``robust`` formula."""
    return Formula({"op": "exp", "args": [Formula._w(f).tree]})


def log(f) -> Formula:
    """Natural logarithm in a ``robust`` formula."""
    return Formula({"op": "log", "args": [Formula._w(f).tree]})


def sin(f) -> Formula:
    """Sine (radians) in a ``robust`` formula."""
    return Formula({"op": "sin", "args": [Formula._w(f).tree]})


def cos(f) -> Formula:
    """Cosine (radians) in a ``robust`` formula."""
    return Formula({"op": "cos", "args": [Formula._w(f).tree]})


def table(f, points) -> Formula:
    """A table of points ``(x, y)`` read at ``f`` by linear interpolation in a ``robust`` formula.
    The ``x`` must increase; the checker refuses a range of ``f`` outside the table."""
    pts = [[_rat(Fraction(x)), _rat(Fraction(y))] for x, y in points]
    return Formula({"op": "table", "args": [Formula._w(f).tree], "points": pts})


def table2(f, g, rows) -> Formula:
    """A table of two inputs read at ``(f, g)`` in a ``robust`` formula. ``rows`` is a list of
    ``(y, points)``: each row sits at one value ``y`` of ``g`` and has points ``(x, z)`` along
    ``f``. Each row is read at ``f`` on straight lines, then the value at ``g`` is read on the
    straight line between the two rows around it. The ``y`` and the ``x`` of each row must
    increase; the checker refuses ranges outside the table."""
    out = [{"at": _rat(Fraction(y)),
            "points": [[_rat(Fraction(x)), _rat(Fraction(z))] for x, z in pts]}
           for y, pts in rows]
    return Formula({"op": "table2", "args": [Formula._w(f).tree, Formula._w(g).tree],
                    "rows": out})


def atan(f) -> Formula:
    """Arctangent (radians) in a ``robust`` formula."""
    return Formula({"op": "atan", "args": [Formula._w(f).tree]})


def asin(f) -> Formula:
    """Arcsine (radians) in a ``robust`` formula; the checker needs the range of ``f`` within
    [-1, 1]."""
    return Formula({"op": "asin", "args": [Formula._w(f).tree]})


def tan(f) -> Formula:
    """Tangent (radians) in a ``robust`` formula, written as ``sin(f) / cos(f)``."""
    return sin(f) / cos(f)


def acos(f) -> Formula:
    """Arccosine (radians) in a ``robust`` formula, written as ``pi / 2 - asin(f)``."""
    return PI / 2 - asin(f)


PI = Formula({"op": "pi"})
"""The number pi in a ``robust`` formula (the checker bounds it to 20 decimals)."""


def inp(i: int) -> Formula:
    """Input number ``i`` of a ``robust`` formula."""
    return Formula({"input": int(i)})


def _tree(f) -> dict:
    return f.tree if isinstance(f, Formula) else f


def _inputs(inputs) -> list:
    return [{"name": n, "lo": _rat(Fraction(lo)), "hi": _rat(Fraction(hi))} for n, lo, hi in inputs]


def robust_certificate(*, formula, inputs, low=None, high=None, split=None) -> dict:
    """A ``robust`` certificate (formula tree, input ranges, limits).

    ``split`` is how many times the checker may cut the ranges in two (default 12)."""
    cert = {"kind": "robust", "formula": _tree(formula), "inputs": _inputs(inputs)}
    if low is not None:
        cert["low"] = _rat(Fraction(low))
    if high is not None:
        cert["high"] = _rat(Fraction(high))
    if split is not None:
        cert["split"] = int(split)
    return cert



def _branches(branches) -> list:
    """Branches as (a, b, g) or (a, b, g, limit) tuples, or as dicts."""
    out = []
    for b in branches:
        if isinstance(b, dict):
            out.append(b)
            continue
        d = {"a": int(b[0]), "b": int(b[1]), "g": _rat(Fraction(b[2]))}
        if len(b) > 3 and b[3] is not None:
            d["limit"] = _rat(Fraction(b[3]))
        out.append(d)
    return out


def potential_network_certificate(*, free, fixed, branches, sources, v, R=None, node_limit=None) -> dict:
    """A ``potential-network`` certificate (nodes, potentials, conductances, flows)."""
    cert = {"kind": "potential-network", "free": int(free), "fixed": [_rat(Fraction(x)) for x in fixed], "branches": _branches(branches), "sources": [_rat(Fraction(x)) for x in sources], "v": [_rat(Fraction(x)) for x in v]}
    if R is not None:
        cert["R"] = [[_rat(Fraction(x)) for x in row] for row in R]
    if node_limit is not None:
        cert["nodeLimit"] = [_rat(Fraction(x)) for x in node_limit]
    return cert


def buckling_certificate(*, K, KG, factor, trial=None, required=None, level=None, load=None,
                         displacement=None, limit=None) -> dict:
    """A ``buckling`` certificate (stiffness matrices, load factor).

    ``level``, ``load``, ``displacement`` and ``limit`` (all four or none) add a second-order
    check: ``(K - level KG) displacement = load`` and every ``|displacement| <= limit``."""
    cert = {"kind": "buckling", "K": [[_rat(Fraction(x)) for x in row] for row in K], "KG": [[_rat(Fraction(x)) for x in row] for row in KG], "factor": _rat(Fraction(factor))}
    if trial is not None:
        cert["trial"] = [_rat(Fraction(x)) for x in trial]
    if required is not None:
        cert["required"] = _rat(Fraction(required))
    if level is not None:
        cert["level"] = _rat(Fraction(level))
        cert["load"] = [_rat(Fraction(x)) for x in load]
        cert["displacement"] = [_rat(Fraction(x)) for x in displacement]
        cert["limit"] = _rat(Fraction(limit))
    return cert


def root_certificate(*, formula, inputs, unknown, unique=False, split=None) -> dict:
    """A ``root`` certificate (formula tree, input ranges, unknown index).

    ``unique=True`` asks the checker to prove that the root is the only one in the range.
    ``split`` (default 12) is how many times the checker may cut the ranges in half to show
    that the slope keeps one sign."""
    cert = {"kind": "root", "formula": _tree(formula), "inputs": _inputs(inputs),
            "unknown": int(unknown)}
    if unique:
        cert["unique"] = True
    if split is not None:
        cert["split"] = int(split)
    return cert


def _frac(x, den) -> Fraction:
    """A float rounded to a fraction with denominator at most ``den``; fractions are kept."""
    return Fraction(x).limit_denominator(den) if isinstance(x, float) else Fraction(x)


def trajectory_certificate(*, equations, state, times, states, start_error, radius,
                           parameters=(), low=None, high=None, coordinates=None,
                           mid_states=None, den=10**9) -> dict:
    """A ``trajectory`` certificate: a path computed by an ODE solver, checked by the Lean checker.

    ``equations`` are formulas for ``x' = F(t, x, p)``, one per name in ``state``: inputs
    ``0 .. n-1`` are the state values, input ``n`` is the time, inputs after it the parameters
    (``(name, lo, hi)``). ``times`` and ``states`` are the solver's output; floats are rounded to
    fractions with denominator at most ``den`` (the checker proves its claim about the path it is
    given, so rounding cannot make a wrong path pass). ``start_error`` (JSON ``startError``) bounds how far the true start
    is from the first state, ``radius`` is the tube where the checker bounds how fast the equations
    change. ``low`` and ``high`` give a limit per state value (``None`` for none).

    ``coordinates=(P, Q)`` (square matrices, rows first, with ``P Q = I``) is for systems that
    swing: ``x = P w`` and ``w = Q x``, in coordinates where the swing is a turning. The checker
    proves ``P Q = I`` and measures errors there as one length.

    ``mid_states`` (one per step) is the solver's state at the middle of each step. The checker
    then joins the three states by a parabola, which follows a curve much better than a line, so
    far fewer steps are needed."""
    cert = {"kind": "trajectory", "equations": [_tree(f) for f in equations],
            "state": list(state), "parameters": _inputs(parameters),
            "times": [_rat(_frac(t, den)) for t in times],
            "states": [[_rat(_frac(v, den)) for v in row] for row in states],
            "startError": _rat(Fraction(start_error)), "radius": _rat(Fraction(radius))}
    for key, lim in (("low", low), ("high", high)):
        if lim is not None:
            cert[key] = [None if v is None else _rat(Fraction(v)) for v in lim]
    if mid_states is not None:
        cert["midStates"] = [[_rat(_frac(v, den)) for v in row] for row in mid_states]
    if coordinates is not None:
        P, Q = coordinates
        cert["coordinates"] = {name: [[_rat(Fraction(v)) for v in row] for row in M]
                               for name, M in (("P", P), ("Q", Q))}
    return cert


def boiler_certificate(*, feed_pressure, feed_temperature, steam_pressure, steam_temperature,
                       flow, heat, tolerance) -> dict:
    """A ``boiler`` certificate: MPa, K, kg/s, kW, relative tolerance."""
    data = {"feedPressure": feed_pressure, "feedTemperature": feed_temperature,
            "steamPressure": steam_pressure, "steamTemperature": steam_temperature,
            "flow": flow, "heat": heat, "tolerance": tolerance}
    return {"kind": "boiler", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def turbine_certificate(*, in_pressure, in_temperature, out_pressure, out_temperature, flow,
                        power, tolerance) -> dict:
    """A ``turbine`` certificate: MPa, K, kg/s, kW, relative tolerance."""
    data = {"inPressure": in_pressure, "inTemperature": in_temperature,
            "outPressure": out_pressure, "outTemperature": out_temperature, "flow": flow,
            "power": power, "tolerance": tolerance}
    return {"kind": "turbine", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def wet_steam_certificate(*, temperature, dryness, enthalpy, tolerance) -> dict:
    """A ``wet-steam`` certificate: K, dryness from 0 to 1, kJ/kg, absolute tolerance in kJ/kg."""
    data = {"temperature": temperature, "dryness": dryness, "enthalpy": enthalpy,
            "tolerance": tolerance}
    return {"kind": "wet-steam", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def wet_turbine_certificate(*, in_pressure, in_temperature, out_temperature, out_dryness, flow,
                            power, tolerance) -> dict:
    """A ``wet-turbine`` certificate: MPa, K, dryness, kg/s, kW, relative tolerance."""
    data = {"inPressure": in_pressure, "inTemperature": in_temperature,
            "outTemperature": out_temperature, "outDryness": out_dryness, "flow": flow,
            "power": power, "tolerance": tolerance}
    return {"kind": "wet-turbine", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def water_certificate(phase: str, *, pressure, temperature, enthalpy, volume,
                      tolerance) -> dict:
    """A ``water`` certificate: ``phase`` is ``"liquid"`` or ``"steam"``; pressure in MPa,
    temperature in K, enthalpy in kJ/kg, volume in m³/kg, relative tolerance."""
    data = {"pressure": pressure, "temperature": temperature, "enthalpy": enthalpy,
            "volume": volume, "tolerance": tolerance}
    return {"kind": "water", "phase": phase, **{k: _rat(Fraction(x)) for k, x in data.items()}}


def braking_certificate(*, speed, reaction, slowing, distance) -> dict:
    """A ``braking`` certificate, in consistent units (for example m and s)."""
    data = {"speed": speed, "reaction": reaction, "slowing": slowing, "distance": distance}
    return {"kind": "braking", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def route_certificate(links, start: int, finish: int, *, route=None) -> dict:
    """A ``route`` certificate. ``links`` is a list of one-way ``(from, to, length)``, lengths not
    negative. The shortest route is found unless it is given; prices are distances from ``start``."""
    links = [(a, b, Fraction(w)) for a, b, w in links]
    n = 1 + max(max(a, b) for a, b, _ in links)
    far = sum(w for _, _, w in links) + 1
    price, last = [far] * n, [None] * n
    price[start] = Fraction(0)
    for _ in range(n):
        for a, b, w in links:
            if price[a] + w < price[b]:
                price[b], last[b] = price[a] + w, a
    if route is None:
        route = [finish]
        while last[route[0]] is not None:
            route.insert(0, last[route[0]])
    return {"kind": "route", "links": [{"a": a, "b": b, "length": _rat(w)} for a, b, w in links],
            "route": list(route), "prices": [_rat(x) for x in price]}


def risk_certificate(parts, causes, *, limit) -> dict:
    """A ``risk`` certificate: ``parts`` are chances of failure, ``causes`` sets of parts that must
    all fail for the accident."""
    return {"kind": "risk", "parts": [_rat(Fraction(x)) for x in parts],
            "causes": [list(c) for c in causes], "limit": _rat(Fraction(limit))}


def cable_certificate(*, span, load, pull, strength, sag) -> dict:
    """A ``cable`` certificate, in consistent units."""
    data = {"span": span, "load": load, "pull": pull, "strength": strength, "sag": sag}
    return {"kind": "cable", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def storeys_certificate(floors) -> dict:
    """A ``storeys`` certificate. ``floors`` is a list of ``(force, stiffness, strength, drift)``,
    lowest first. The forces are given: no seismic standard is checked."""
    names = ("force", "stiffness", "strength", "drift")
    return {"kind": "storeys", **{name: [_rat(Fraction(f[i])) for f in floors]
                                  for i, name in enumerate(names)}}


def logic_certificate(inputs: int, left, right) -> dict:
    """A ``logic`` certificate: two circuits, each ``(gates, outputs)``. ``gates`` is a list of the
    two wires each NAND gate reads; wires are numbered, inputs first."""
    circuit = lambda c: {"gates": [list(g) for g in c[0]], "outputs": list(c[1])}
    return {"kind": "logic", "inputs": inputs, "left": circuit(left), "right": circuit(right)}


def amplifier_certificate(*, alone, r, s, tolerance, low, high) -> dict:
    """An ``amplifier`` certificate: resistances ``r`` (to ground) and ``s`` (feedback) with a
    relative ``tolerance``; the gain must lie between ``low`` and ``high``."""
    r, s, t = Fraction(r), Fraction(s), Fraction(tolerance)
    data = {"alone": alone, "rLow": r * (1 - t), "rHigh": r * (1 + t), "sLow": s * (1 - t),
            "sHigh": s * (1 + t), "low": low, "high": high}
    return {"kind": "amplifier", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def queue_certificate(*, arrive, serve, places: int, lost) -> dict:
    """A ``queue`` certificate: at most the share ``lost`` of the customers finds the line full."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "queue", "arrive": q(arrive), "serve": q(serve), "places": places,
            "lost": q(lost)}


def sampling_certificate(*, size: int, allowed: int, good, refuse, bad, miss) -> dict:
    """A ``sampling`` certificate: a batch with a share ``good`` of bad parts is refused with a
    chance of at most ``refuse``; one with a share ``bad`` is accepted with at most ``miss``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "sampling", "size": size, "allowed": allowed, "good": q(good),
            "refuse": q(refuse), "bad": q(bad), "miss": q(miss)}


def dosing_certificate(*, dose, keep_low, keep_high, after: int, low, high) -> dict:
    """A ``dosing`` certificate. A model only, not medical advice."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "dosing", "dose": q(dose), "keepLow": q(keep_low), "keepHigh": q(keep_high),
            "after": after, "low": q(low), "high": q(high)}


def tolerance_certificate(parts, *, low, high) -> dict:
    """A ``tolerance`` certificate. ``parts`` is a list of ``(weight, nominal, tolerance)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "tolerance", "parts": [{"weight": q(w), "nominal": q(m), "tolerance": q(t)}
                                           for w, m, t in parts], "low": q(low), "high": q(high)}


def concrete_section_certificate(*, width, depth, steel, yield_stress, modulus, stress, ratio,
                                 strain, moment) -> dict:
    """A ``concrete-section`` certificate, in consistent units. No standard is checked."""
    data = {"width": width, "depth": depth, "steel": steel, "yield": yield_stress,
            "modulus": modulus, "stress": stress, "ratio": ratio, "strain": strain,
            "moment": moment}
    return {"kind": "concrete-section", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def schedule_certificate(duration, before, *, start=None, finish=None, critical=None) -> dict:
    """A ``schedule`` certificate. ``before`` holds pairs ``(i, j)``: task ``i`` ends before ``j``
    starts. The earliest plan and its critical chain are computed unless given."""
    d = [Fraction(x) for x in duration]
    s, last = [Fraction(0)] * len(d), [None] * len(d)
    for _ in d:  # enough passes when there is no loop of dependencies
        for i, j in before:
            if s[i] + d[i] > s[j]:
                s[j], last[j] = s[i] + d[i], i
    end = max(range(len(d)), key=lambda i: s[i] + d[i])
    chain, i = [], end
    while i is not None and len(chain) <= len(d):
        chain.insert(0, i)
        i = last[i]
    s = s if start is None else [Fraction(x) for x in start]
    finish = s[end] + d[end] if finish is None else Fraction(finish)
    return {"kind": "schedule", "duration": [_rat(x) for x in d],
            "before": [list(e) for e in before], "start": [_rat(x) for x in s],
            "finish": _rat(finish), "critical": chain if critical is None else list(critical)}


def floating_certificate(*, length, breadth, deck, mass, centre, water, tilt, margin) -> dict:
    """A ``floating`` certificate for a box-shaped barge, in consistent units; ``tilt`` is the
    tangent of the largest tilt."""
    data = {"length": length, "breadth": breadth, "deck": deck, "mass": mass, "centre": centre,
            "water": water, "tilt": tilt, "margin": margin}
    return {"kind": "floating", **{k: _rat(Fraction(x)) for k, x in data.items()}}


def drift_certificate(A, *, disturbance, start, box, limit, spread=None) -> dict:
    """A ``drift`` certificate for ``x[k+1] = A x[k] + w[k]``: no step goes beyond ``limit``.
    ``spread`` is the tolerance of each entry of ``A`` (none by default)."""
    vec = lambda v: [_rat(Fraction(x)) for x in v]
    spread = spread or [[0] * len(row) for row in A]
    return {"kind": "drift", "A": [vec(r) for r in A], "spread": [vec(r) for r in spread],
            "disturbance": vec(disturbance), "start": vec(start), "box": vec(box),
            "limit": vec(limit)}


def footing_certificate(layers, *, width, length, load, moment, pressure, settlement) -> dict:
    """A ``footing`` certificate. ``layers`` is a list of ``(thickness, stiffness)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "footing", "width": q(width), "length": q(length), "load": q(load),
            "moment": q(moment), "pressure": q(pressure),
            "layers": [{"thickness": q(t), "stiffness": q(e)} for t, e in layers],
            "settlement": q(settlement)}


def heat_loss_certificate(walls, *, room, cold, extra, heating, dew) -> dict:
    """A ``heat-loss`` certificate. ``walls`` is a list of ``(area, inside, outside, layers)``,
    ``layers`` a list of ``(thickness, conductivity)``."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "heat-loss", "room": q(room), "cold": q(cold), "extra": q(extra),
            "heating": q(heating), "dew": q(dew),
            "walls": [{"area": q(a), "inside": q(i), "outside": q(o),
                       "layers": [{"thickness": q(t), "conductivity": q(c)} for t, c in ls]}
                      for a, i, o, ls in walls]}


def flash_certificate(z, k, *, bits: int = 20, bracket=None) -> dict:
    """A ``flash`` certificate: the share of vapour of a feed ``z`` with equilibrium numbers ``k``
    lies in a bracket, found by halving ``bits`` times unless ``bracket`` is given."""
    z, k = [Fraction(x) for x in z], [Fraction(x) for x in k]
    lo, hi = (Fraction(0), Fraction(1)) if bracket is None else map(Fraction, bracket)
    for _ in range(bits if bracket is None else 0):
        mid = (lo + hi) / 2
        if sum(a * (b - 1) / (1 + mid * (b - 1)) for a, b in zip(z, k)) >= 0:
            lo = mid
        else:
            hi = mid
    return {"kind": "flash", "z": [_rat(x) for x in z], "k": [_rat(x) for x in k],
            "lo": _rat(lo), "hi": _rat(hi)}


def storage_certificate(hours, *, into, out, start, reserve, capacity, max_charge, max_discharge,
                        max_bought) -> dict:
    """A ``storage`` certificate. ``hours`` is a list of
    ``(solar, demand, bought, charge, discharge)``, energies per step."""
    q = lambda x: _rat(Fraction(x))
    names = ("solar", "demand", "bought", "charge", "discharge")
    return {"kind": "storage", "into": q(into), "out": q(out), "start": q(start),
            "reserve": q(reserve), "capacity": q(capacity), "maxCharge": q(max_charge),
            "maxDischarge": q(max_discharge), "maxBought": q(max_bought),
            "hours": [{n: q(x) for n, x in zip(names, h, strict=True)} for h in hours]}


def heat_exchanger_certificate(arrangement, *, hot_flow, cold_flow, conductance, hot, cold,
                               needed, tests, conditions=None) -> dict:
    """A ``heat-exchanger`` certificate. ``arrangement`` is ``"parallel"`` or ``"counter"``;
    flows are heat capacity flows; each test gives at least ``hotFlow``, ``coldFlow``, ``hot``
    and ``cold``. The checker refuses a use outside the tests."""
    data = {"hotFlow": hot_flow, "coldFlow": cold_flow, "conductance": conductance, "hot": hot,
            "cold": cold, "needed": needed}
    return {"kind": "heat-exchanger", "arrangement": arrangement,
            **{k: _rat(Fraction(x)) for k, x in data.items()},
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


# ---------------------------------------------------------------------------
# Fatigue of metals (kind = "fatigue")
# ---------------------------------------------------------------------------

def fatigue_certificate(history, *, constant, slope: int, limit, tests, conditions=None) -> dict:
    """A ``fatigue`` certificate. ``history`` is a list of ``(stress range, cycles)``; the life
    at the stress range ``S`` is ``constant / S**slope``. Each test gives at least ``stress``.
    The checker refuses a stress outside the tests."""
    q = lambda x: _rat(Fraction(x))
    return {"kind": "fatigue", "constant": q(constant), "slope": slope, "limit": q(limit),
            "history": [{"stress": q(s), "cycles": q(n)} for s, n in history],
            "tests": [_parameters(t) for t in tests], "conditions": _parameters(conditions or {})}


# ---------------------------------------------------------------------------
# Worker dose limits, by country (kind = "worker-dose")
# ---------------------------------------------------------------------------

#: France: transcription of the Code du travail, R. 4451-6 to R. 4451-8 (country, law).
FR_CODE_TRAVAIL_V1 = ("FR", "code-travail-dose-v1")


def worker_dose_certificate(whole_body, skin, extremities, lens, *, country: str, law: str,
                            reading: str, group: str = "adult", unborn=None) -> dict:
    """A ``worker-dose`` certificate: monthly doses in mSv, oldest first.
    ``skin`` is for the most exposed 1 cm². ``country`` is an ISO 3166-1 two-letter
    code and ``law`` a regulation of that country. ``reading`` says what
    "consecutive months" means (``"calendar-months"`` or ``"any-day"``); it has no
    default, because the law does not say. ``group`` is ``"adult"`` or ``"young"``."""
    cert = {"kind": "worker-dose", "country": country, "law": law, "reading": reading, "group": group}
    for name, doses in (("wholeBody", whole_body), ("skin", skin),
                        ("extremities", extremities), ("lens", lens)):
        cert[name] = [_rat(Fraction(x)) for x in doses]
    if unborn is not None:
        cert["unborn"] = _rat(Fraction(unborn))
    return cert


# ---------------------------------------------------------------------------
# Discounted cash flow (kind = "cash-flow")
# ---------------------------------------------------------------------------

def npv_exact(rate, cashflows) -> Fraction:
    r = Fraction(rate)
    return sum((Fraction(c) / (1 + r) ** t for t, c in enumerate(cashflows)), Fraction(0))


def irr_bracket(cashflows, lo=Fraction(-99, 100), hi=Fraction(10), width=Fraction(1, 10**6)
                ) -> tuple[Fraction, Fraction]:
    """A bracket ``[lo, hi]`` with ``NPV(lo) > 0 > NPV(hi)`` and ``hi − lo ≤ width``,
    by bisection on exact NPV values (rates on a grid of ``width``)."""
    lo, hi = Fraction(lo), Fraction(hi)
    if not (npv_exact(lo, cashflows) > 0 > npv_exact(hi, cashflows)):
        raise ValueError("NPV does not change sign from positive to negative in the search bracket")
    while hi - lo > width:
        mid = (lo + hi) / 2
        mid = Fraction(round(mid / width)) * width
        if mid <= lo or mid >= hi:
            break
        v = npv_exact(mid, cashflows)
        if v > 0:
            lo = mid
        elif v < 0:
            hi = mid
        else:  # exact root on the grid: bracket it tightly
            lo, hi = mid - width / 2, mid + width / 2
            break
    return lo, hi


def cash_flow_certificate(cashflows, discount_rate=None, bracket=True) -> dict:
    """A ``cash-flow`` certificate: exact NPV at ``discount_rate`` and, with
    ``bracket=True``, an IRR bracket of width ``10⁻⁶``."""
    cf = [Fraction(c) for c in cashflows]
    cert = {"kind": "cash-flow", "cashflows": [_rat(c) for c in cf]}
    if discount_rate is not None:
        cert["discountRate"] = _rat(Fraction(discount_rate))
    if bracket:
        lo, hi = irr_bracket(cf)
        cert["irrBracket"] = [_rat(lo), _rat(hi)]
    return cert


@dataclass
class CheckResult:
    """Outcome of checking one certificate."""

    file: str
    ok: bool
    error: str | None = None
    nodes: int | None = None
    elements: int | None = None
    kind: str | None = None
    #: "stable", "determinate", "mechanism" (trusses) or "exponentially-stable"
    verdict: str | None = None
    #: Lyapunov certificates: the certified contraction rate, as "num/den"
    rho: str | None = None
    #: continuous-time Lyapunov certificates: the certified decay rate, "num/den"
    alpha: str | None = None
    #: pipe networks: certified energy tolerance and total supply, "num/den"
    tolerance: str | None = None
    supply: str | None = None
    #: DC power flow: power injected at the slack bus, "num/den"
    slack_injection: str | None = None
    #: natural frequencies: certified lower bound on every ω², "num/den"
    lam: str | None = None
    #: natural frequencies: Rayleigh upper bound on the smallest ω², "num/den"
    upper: str | None = None
    #: cash flows: exact NPV at the discount rate, and the IRR bracket
    npv: str | None = None
    irr_bracket: str | None = None
    #: Lyapunov with a disturbance: the proved ultimate bound on every x[k]ᵢ², "num/den"
    ultimate_bound: str | None = None


def check(certs: Sequence[dict | str | Path], checker: Path | None = None,
          timeout: float = 600) -> list[CheckResult]:
    """Check certificates (dicts or paths) with the Lean checker.

    Raises ``RuntimeError`` on usage or environment errors (exit status 2).
    """
    checker = checker or ENGLIB_HOME / "scripts" / "englib-check"
    if not Path(checker).exists():
        raise RuntimeError(f"englib-check not found at {checker}: set ENGLIB_HOME to a built "
                           "Englib checkout (lake exe cache get && lake build) or pass checker=")
    with tempfile.TemporaryDirectory(prefix="englib-") as tmp:
        paths = []
        for j, c in enumerate(certs):
            if isinstance(c, dict):
                path = Path(tmp) / f"cert{j}.json"
                path.write_text(json.dumps(c))
                paths.append(str(path))
            else:
                paths.append(str(c))
        proc = subprocess.run([str(checker), "--json", *paths], capture_output=True,
                              text=True, timeout=timeout)
    if proc.returncode == 2:
        raise RuntimeError(f"englib-check failed: {proc.stderr.strip()}")
    results = []
    for line in proc.stdout.splitlines():
        o = json.loads(line)
        results.append(CheckResult(o["file"], o["ok"], o.get("error"), o.get("nodes"),
                                   o.get("elements"), o.get("kind"), o.get("verdict"),
                                   o.get("rho"), o.get("alpha"), o.get("tolerance"),
                                   o.get("supply"), o.get("slackInjection"),
                                   o.get("lambda"), o.get("upper"), o.get("npv"),
                                   o.get("irrBracket"), o.get("ultimateBound")))
    return results


def axial_forces(p: TrussProblem, q: Sequence[Fraction]) -> list[float]:
    """Member axial forces ``N_e = q_e * L_e`` (floating point; ``L_e`` needs a sqrt)."""
    out = []
    for (u, v), qe in zip(p.elements, q):
        L = sum((p.coords[v][k] - p.coords[u][k]) ** 2 for k in range(p.dim)) ** 0.5
        out.append(float(qe) * float(L))
    return out
