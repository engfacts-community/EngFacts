# Architecture

## Dependency graph

```
Core.Units  (Init)        Core.Graph  (Init)
     │                         │
Core.Bounds (Mathlib)     Civil.Mesh ── Civil.Boundary ── Civil.Equilibrium ── Cert.Schema (+ Lean.Json)
                                                                  │                 │
                                                            Civil.Statics           │
                                                                  │                 │
                                                          Civil.Determinacy                  │
                                                                  │                 │
                                                           Civil.Assembly ──────── Cert.Stability
Control.StateSpace ── Control.Stability ── Control.Lyapunov ── Cert.Lyapunov
        └──────────── Control.Feedback
                                    CheckCert.lean (run by scripts/engfacts-check) imports all Cert.*
```

`Core.Units` and `Core.Graph` depend only on Lean core, so they build in
seconds. Other modules import the **specific** Mathlib files they need,
never `import Mathlib`.

## Design principles

1. **Types carry the invariants.** Node indices are `Fin n`; edges carry
   `u ≠ v`; meshes carry non-degeneracy; boundaries carry non-emptiness and
   attachment; interconnections share index types so dimensions must match.
2. **Prop for specification, Bool for checking, soundness linking them.**
   Every Bool checker (`connectedFromB`, `checkB`, `checkJson`) has a
   theorem that `true` implies the `Prop`. For finite decidable properties
   the checker *is* `decide`, so soundness is `of_decide_eq_true`.
3. **Exact first.** Equilibrium uses the force-density formulation, which
   is polynomial in the data (no square roots), so it holds over any
   commutative ring and is exactly checkable on rationals.
4. **Generic over the carrier.** `StateSpace R σ ι ο` works over any
   `CommRing` and any `Fintype` index types: `ℤ` for kernel computation,
   `ℚ` for certificates, `ℝ` for analysis (`ContLTI`).
5. **Smart constructors for external data.** `Edge.mk?`, `Mesh.mk?`,
   `Boundary.mk?` return `Option` and discharge proof fields by decision
   procedures; `Mesh.ofDecide` does the same at compile time.

## Certificate flow

```
imperative solver ──► cert.json ──► Cert.verifyJson ──► VerifiedTruss { ..., valid : sol.Valid }
                                        │                        │
                                   Except String           theorems apply
                                   diagnostics             (force_balance, ...)
```

`scripts/engfacts-check` runs `CheckCert.lean` in the Lean interpreter
against the prebuilt `.olean` files (about 1.4–1.6 s per call on a GitHub-hosted
runner, depending on its CPU; dominated by loading the environment, so pass many certificates per
call; slower on older or busy machines).

For a kernel-level guarantee on a specific design, state
`theorem my_design_valid : mySol.Valid := by decide +kernel` over typed data
(see `Tests/Smoke.lean`). A code generator that emits such a Lean file from
a certificate is on the roadmap.
