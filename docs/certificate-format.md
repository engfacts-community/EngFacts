# Truss certificate format (v0.1)

A truss certificate is a JSON object that **claims** a static equilibrium
state of a pin-jointed truss. `scripts/engfacts-check` accepts it only if the
claim holds exactly. The machine-readable schema is
[`schemas/truss-certificate.schema.json`](../schemas/truss-certificate.schema.json);
the authoritative definition is `EngFacts/Cert/Schema.lean`.

## Numbers

All numbers are exact rationals `{"num": <integer>, "den": <positive integer>}`.
Integers may be arbitrarily large. Fractions need not be in lowest terms.
**Floating-point values are not accepted**: convert them explicitly (see
`examples/python/EngFacts_truss_certificates.ipynb`).

## Fields

| Field | Type | Meaning |
|---|---|---|
| `dim` | integer `d` | spatial dimension (2 or 3 in practice; any `d` is accepted) |
| `coords` | `n × d` rationals | node coordinates; `n` = number of rows |
| `elements` | list of `{u, v, q}` | element between node indices `u`, `v` (0-based) with force density `q` |
| `loads` | `n × d` rationals | applied nodal loads `P` |
| `supports` | list of `{node, restrained}` | `restrained` has `d` booleans, at least one `true` |
| `reactions` | `n × d` rationals | support reactions `r` |

Units must be coherent (e.g. m, N, N/m) but are **not** recorded or checked
in v0.1.

## Model and sign conventions

Force density `q_e = N_e / L_e` (axial force over length), **positive in
tension**. Element `e = (u, v)` exerts on node `u` the force
`q_e (x_v − x_u)` and on node `v` the force `q_e (x_u − x_v)`.

## What is checked

A certificate is accepted iff all of the following hold:

1. `coords`, `loads`, `reactions` have `n` rows of exactly `d` entries; no
   zero denominators;
2. every element has `u, v < n` and `u ≠ v`;
3. no element joins two nodes with identical coordinates;
4. every support has `node < n`, `d` flags and at least one `true` flag;
5. there is at least one support, and every supported node belongs to some
   element;
6. reactions vanish on every unrestrained degree of freedom;
7. **nodal equilibrium** holds exactly at every node and in every direction:
   `Σ_e contrib_e(i) + P_i + r_i = 0`.

On acceptance Lean holds a proof of 6 and 7 (plus the proofs embedded in the
mesh and boundary objects for 2–5), and the library theorems give global
force balance and, for `d = 2`, global moment balance.

## Error messages

| Message | Cause |
|---|---|
| `coords: expected n rows, got m` / `...[i]: expected d entries` | shape |
| `...: zero denominator` | a `den` is 0 |
| `elements[j]: node k out of range` | index ≥ `n` |
| `elements[j]: endpoints coincide` | `u = v` |
| `mesh: some element has coincident endpoint coordinates` | zero-length element |
| `supports[j]: ...` | bad support |
| `boundary: no supports, or a supported node belongs to no element` | boundary |
| `reactions act on unrestrained DOFs` | admissibility |
| `nodal equilibrium fails` | equilibrium |

## Versioning

Breaking changes to the format will bump the minor version (pre-1.0) and add
a `"format"` field; v0.1 certificates have none.
