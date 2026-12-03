# Tutorial: from zero to a verified truss

This tutorial takes about 20 minutes. It assumes no prior Lean experience.

## 1. Install

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
git clone https://github.com/englib-community/Englib && cd Englib
lake exe cache get     # downloads prebuilt Mathlib (~5 GB); never skip this
lake build
```

Editor: VS Code with the *Lean 4* extension. Open any `.lean` file and the
infoview shows goals and errors live.

## 2. Check a certificate (no Lean knowledge needed)

```bash
scripts/englib-check examples/certificates/valid_triangle.json
# OK   examples/certificates/valid_triangle.json  (nodes = 3, dim = 2, elements = 3)
scripts/englib-check examples/certificates/invalid_equilibrium.json
# FAIL examples/certificates/invalid_equilibrium.json: nodal equilibrium fails
```

Open `valid_triangle.json`: node coordinates, three elements with force
densities `q`, a downward load at the apex, a pinned and a roller support,
and the reactions. The format is in [certificate-format.md](certificate-format.md).

## 3. Produce certificates from your own program

```bash
cd examples/python && python3 warren_truss.py 6
```

Read `python/englib_cert/__init__.py`: the only Englib-specific parts are
`to_certificate` (about 10 lines) and `check` (calls the CLI). Equivalent
programs exist in C++, Fortran, Java and Rust under `examples/`. The notebook
`Englib_truss_certificates.ipynb` shows how to certify a **floating-point**
solution.

## 4. State and prove a fact in Lean

Create `Scratch.lean` at the repository root:

```lean
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation
open Englib

-- A two-bar truss: nodes (0,0), (2,0), (1,1); bars 0–2 and 1–2; no bottom chord.
def m : Mesh 3 2 ℤ :=
  Mesh.ofDecide ![![0, 0], ![2, 0], ![1, 1]] [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩]

def bc : Boundary m where
  supports := [Support.pinned 0 (by decide), Support.pinned 1 (by decide)]
  nonempty := by simp
  attached := by decide

-- Load (0, -2) at the apex; both bars in compression (q = -1).
def sol : TrussSolution bc where
  q := ![-1, -1]
  P := ![0, 0, ![0, -2]]
  r := ![![1, 1], ![-1, 1], 0]

theorem sol_valid : sol.Valid := by decide +kernel

-- A free consequence from the library:
example : ∑ i, (sol.P i + sol.r i) = 0 := sol_valid.1.force_balance
```

Run `lake env lean Scratch.lean`. No output means every statement was
checked by the Lean kernel. Change a reaction to a wrong value and run it
again: `decide` fails, pointing at the false claim.

Things to notice:

* `⟨0, 2, by decide⟩` is an edge **with a proof** that `0 ≠ 2`; try
  `⟨1, 1, by decide⟩`.
* `Mesh.ofDecide` refuses coincident nodes at compile time.
* `Support.pinned 0 (by decide)` needs a proof that `d > 0`.

## 5. Control example

```lean
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation
open Englib

def G : DLTI ℤ 2 1 1 where
  A := !![1, 1; 0, 1]
  B := !![0; 1]
  C := !![1, 0]
  D := 0

-- Superposition holds for every system, by a library theorem:
example (x y : Fin 2 → ℤ) (u v : ℕ → Fin 1 → ℤ) (k : ℕ) :
    G.traj (x + y) (u + v) k = G.traj x u k + G.traj y v k :=
  G.traj_add x y u v k

-- Connecting G (1 output) into a 2-input system is a type error:
-- StateSpace.series G (H : DLTI ℤ 3 2 1)   -- does not typecheck
```

## 6. Where to go next

* Read the statements in `Englib/Civil/Truss/Equilibrium.lean`: the docstrings
  explain the model and its limits.
* Want to add something? Read the [beginner's guide](beginners-guide.md).
* [architecture.md](architecture.md) for the design and
  [roadmap.md](roadmap.md) for open problems.
* Before relying on anything: [DISCLAIMER.md](../DISCLAIMER.md).
