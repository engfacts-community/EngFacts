# Englib

Lean 4 library of engineering models with proved theorems, plus checkers for results computed by
other programs. A solver in any language writes a JSON certificate with exact fractions; a Lean
checker accepts it (with a proof) or says what is wrong. The solver is never trusted.

Goal: a complete, general and useful community library. Public repository:
`englib-community/Englib` (Apache-2.0). Website: https://englib-community.github.io/Englib/

## Where things are

- `Englib/Core/`: shared foundations. `Englib/<Field>/`: one folder per group of ANZSRC 2020
  (`docs/classification.json` gives each model its 6-digit field; `docs/classification.md` is generated).
  `Englib/Cert/`: JSON checkers, same tree as the models they check.
- `CheckCert.lean`: the command-line checker, run through `scripts/englib-check`. Its code is in
  `Englib/Cert/Check.lean`, compiled by `lake build`.
- `Tests/`: checked when built. `examples/certificates/`: `valid_*` must pass, `invalid_*` must fail.
- `python/englib_cert/`: Python producers. `examples/{python,cpp,fortran,java,rust}`: example producers.
- `schemas/`: JSON Schemas. `action.yml`: the reusable GitHub Action.
- `docs/organization.md` (layout, module template), `docs/roadmap.md`,
  `docs/certificate-format.md`, `docs/paper/`.

## Rules (CONTRIBUTING.md has the full list)

- No `sorry`, `admit` or `native_decide`. Only the three standard axioms; CI checks every declaration.
- Every definition and public theorem has a docstring saying what it means and what it does not
  (units, signs, simplifications). Never claim that a real structure or device is safe.
- Work over exact numbers (`ℤ`, `ℚ`, any field). Every Bool checker has a soundness theorem.
- Fields never import each other: shared code moves to `Core`. Nothing outside `Cert` imports `Cert`.
- Import specific Mathlib files. `Core.Graph` and `Core.Country` import nothing;
  `Core.Compliance` imports only `Core.Country`.
- `Core.Units` uses Physlib's dimensions; import only `Physlib.Units.*`. The Physlib, Mathlib and
  Lean versions move together.
- No magic numbers. Make every constant a parameter, or name, document and cite it. A design check
  names its law and version (`BucklingLaw`); a released law never changes, it gets a new version.
- Engineering is not only applied physics: in some domains, complying with a law or standard is the
  proof. Keep mathematical, model and compliance claims apart (`docs/architecture.md`). Never
  transcribe a rule from memory: cite issuer, edition, clause and jurisdiction, and have it reviewed.
- The country is a parameter (`Core.Country`, ISO 3166): a national regulation is data, never a
  type, module or certificate kind of its own.
- A validated model must refuse use outside its range: use `Core.Validity` (the proof needs
  membership in the range), with the range computed from the tests.
- Never post issues, comments or messages in the user's name; draft the text instead.
- Lines of at most 100 characters; standard file header; any warning fails CI.

## Commands

```bash
lake exe cache get                   # first time; never build Mathlib
nice -n 19 lake build --wfail && nice -n 19 lake test
python3 scripts/mk_all.py            # after adding a file: regenerates Englib.lean
python3 scripts/check_layers.py      # import rules, fields
python3 scripts/classification.py    # after a new module: add its field to the JSON first
lake env lean scripts/Lint.lean
lake env lean --run scripts/CheckAxioms.lean
scripts/englib-check examples/certificates/valid_*.json
```

`scripts/ci_local.sh` runs the Lean CI job, but rebuilds Englib from scratch. Prefer GitHub
Actions for full runs.

## When changing things

- New module: run `mk_all.py`, add its field to `docs/classification.json`, add a test, update the README table, `docs/organization.md`,
  `docs/architecture.md` and `CHANGELOG.md`.
- New certificate kind: also the dispatch in `Englib/Cert/Check.lean`, schema, `docs/certificate-format.md`,
  Python producer, valid and invalid examples.
- Release: the version is in `lakefile.toml`, `python/pyproject.toml`, `CITATION.cff`, `README.md`
  and `CHANGELOG.md`. Tag `vX.Y.Z`; Reservoir reads these tags.
- Sign commits off (`git commit -s`).

## Reservoir

There is no upload. Reservoir scans GitHub and needs a public non-fork repository, a root
`lake-manifest.json`, a recognised open-source license and 2 stars. All are met. Its scan uses GitHub
code search, so a repository missing from that search is not found. Check the listing at
https://reservoir.lean-lang.org/@englib-community/englib. The package details it shows come from
`lakefile.toml` (preview: `lake reservoir-config`) and from the GitHub description and topics.
