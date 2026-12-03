# Beginner's guide: add your own work

You do not need to know Lean to help. This guide starts from zero.

## What Englib is, in one minute

1. An engineer writes a **rule**. Example: "the rod must not be pulled too hard".
2. Englib contains a **proof**: if the rule passes, the model gives the promised result.
3. A computer program called **Lean** checks the proof, so nobody has to trust it on faith.

A proof is about a *model*. It never says that a real object is safe: the model can be wrong, or
used in the wrong place. See the [disclaimer](../DISCLAIMER.md).

## Choose how to help

| You know | You can |
|---|---|
| Engineering | Check that a model is right, or propose a new one |
| Any programming language | Write a program that produces files for the checker ([examples](../examples/README.md)) |
| Lean or mathematics | Add models and proofs |
| None of these | Try the [tutorial](tutorial.md) and report what is unclear |

Finding a wrong or misleading statement is one of the most useful things you can do.
[Open an issue](https://github.com/englib-community/Englib/issues) and say what is wrong.

## Words you will meet

| Word | Meaning |
|---|---|
| **Lean** | The language that checks proofs |
| **Mathlib** | A big library of proved mathematics that Englib uses |
| **theorem** | A statement with a proof |
| **`structure`** | A group of named values |
| **`Prop`** | A statement that can be true or false |
| **`ℚ`** and **`ℝ`** | Exact fractions, and all real numbers |
| **certificate** | A file with numbers that Englib can check |
| **pull request** | A proposal to change the project, on GitHub |

## Step 1. Install

Follow step 1 of the [tutorial](tutorial.md). It needs about 5 GB of downloads. Do not skip
`lake exe cache get`: without it, your computer works for hours.

## Step 2. Your first model

A rod holds a weight. The **stress** is the force divided by the area of the cut across the rod.
It must stay below an allowed value. Copy this into a new file, `Scratch.lean`, in the main folder:

<!-- The same code is in Tests/Guide.lean; scripts/check_guide.py compares them. -->
```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# A rod that holds a weight

The example of `docs/beginners-guide.md`.
-/

namespace Englib

/-- A straight rod that holds a weight, in consistent units (for example N and mm). -/
structure Rod where
  /-- Largest weight. -/
  load : ℚ
  /-- Area of the cut across the rod. -/
  area : ℚ
  /-- Largest allowed stress (force per area). -/
  allowed : ℚ

/-- The rule: the numbers make sense, and the stress is allowed. -/
def Rod.Check (r : Rod) : Prop :=
  0 < r.area ∧ r.load ≤ r.allowed * r.area

/-- Lean can decide the rule for any given rod. -/
instance Rod.decidableCheck (r : Rod) : Decidable r.Check := by
  unfold Rod.Check
  infer_instance

/-- **Every weight up to the largest one gives an allowed stress.** Simple pull only: bending,
holes, rust and repeated loads are not covered. -/
theorem Rod.stress_le {r : Rod} (h : r.Check) {weight : ℝ} (hw : weight ≤ r.load) :
    weight / r.area ≤ r.allowed := by
  have area_pos : (0 : ℝ) < r.area := by exact_mod_cast h.1
  have strong : (r.load : ℝ) ≤ r.allowed * r.area := by exact_mod_cast h.2
  rw [div_le_iff₀ area_pos]
  exact hw.trans strong

/-- A good rod is accepted, and one that is too thin is refused. -/
example : (⟨1000, 20, 60⟩ : Rod).Check ∧ ¬ (⟨1000, 10, 60⟩ : Rod).Check := by
  decide +kernel

end Englib
```

Check it:

```bash
lake env lean Scratch.lean
```

**Nothing is printed: every line is proved.** Now break it: change `20` to `10` in the last example,
and run it again. Lean refuses.

## Step 3. Understand it

| Part | What it does |
|---|---|
| `structure Rod` | The data: exact fractions, so no rounding |
| `Rod.Check` | The rule |
| `Rod.decidableCheck` | Lets Lean answer yes or no for given numbers |
| `Rod.stress_le` | The promise, for **every** real weight up to the largest |
| `example` | A test: one good rod, one bad rod |

Inside the proof: `have` adds a small fact, `exact_mod_cast` moves a fact from fractions to real
numbers, `rw` rewrites the goal, and `exact` gives the final reason.

Three habits make a model useful:

- **Say what it does not cover.** See "simple pull only" above.
- **Let the user give the numbers.** Here `allowed` is chosen by the user, not hidden in the code.
- **Test a bad case.** A rule that accepts everything proves nothing.

## Step 4. Add your model to Englib

1. Make your own copy of the project (a *fork*) on GitHub, and a new branch.
2. Choose the folder of your field with [this list](organization.md).
3. Put your model in a new file, with the standard header ([rules](../CONTRIBUTING.md)).
   Copy the layout of a nearby file, such as `Englib/Mechanical/Pressure/ThinVessel.lean`.
4. Move the `example` to `Tests/Smoke.lean`.
5. Run:

```bash
python3 scripts/mk_all.py       # adds your file to the list
python3 scripts/check_layers.py # checks the folder rules
lake build --wfail
lake test
lake env lean scripts/Lint.lean
```

6. Add your module to the tables of the [README](../README.md) and of the
   [other pages that list modules](../CONTRIBUTING.md#pull-request-checklist), and a line to the
   [changelog](../CHANGELOG.md).
7. Save with `git commit -s`. The `-s` says that you have the right to share your work.
8. Open a pull request. The project's computers run the checks again.

A draft is welcome: you can ask for help before everything passes.

## Step 5. Go further

- **Only valid in a tested range?** Use `Core.Validity`: outside the tests, it refuses. Example:
  `Englib/FluidThermal/Fluid/Pump.lean`.
- **A law or a standard?** Give the issuer, edition, clause and country. Never write a rule from
  memory, and do not copy the text of a standard. Example:
  `Englib/Resources/Nuclear/CoreCooling.lean`.
- **Check results of other programs?** Add a certificate. Example:
  `Englib/Cert/Civil/Beam/Design.lean`.

## If something fails

| Message or problem | Try |
|---|---|
| The build takes hours | Stop it, then run `lake exe cache get` |
| `unknown identifier` | An import is missing, or a name is misspelt |
| `unsolved goals` | The proof is not finished: the message shows what is left |
| `linter` warning | Fix the style: long line, missing description, unused name |
| `Englib.lean is stale` | Run `python3 scripts/mk_all.py` |

To find facts already proved, search [Loogle](https://loogle.lean-lang.org) or the
[list of everything in Englib](https://englib-community.github.io/Englib/docs/).

To learn Lean itself: the [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4)
is a good start, then
[Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/).
