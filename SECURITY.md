# Security and soundness policy

EngFacts is used to check engineering results. The most serious problems are
those that make the checker **accept something false**:

* a certificate accepted although the claim it makes is wrong (a soundness
  bug in a checker, in the JSON-to-object mapping, or in the CLI);
* a theorem or definition whose statement does not mean what its docstring
  says, in a way that could mislead an engineer;
* a proof that depends on an axiom other than `propext`, `Quot.sound` and
  `Classical.choice` (CI audits this with `scripts/CheckAxioms.lean`).

## Reporting

* If the problem could be exploited or could cause harm before it is fixed
  (for example, a way to make the checker accept any certificate), report it
  **privately** through GitHub:
  [Security → Report a vulnerability](https://github.com/engfacts-community/EngFacts/security/advisories/new).
* Otherwise, open a public issue with the **Soundness / misleading
  statement** template.

Please include the certificate or Lean snippet, the command you ran, and
what you expected. We aim to acknowledge reports within a week. Fixed
soundness bugs are listed in the [CHANGELOG](CHANGELOG.md) with the affected
versions.

## Supported versions

Pre-1.0, only the latest release and `main` receive fixes.

## Scope

Limitations of the models themselves (for example, that a truss certified
stable may still buckle) are documented in [DISCLAIMER.md](DISCLAIMER.md);
they are not security issues, but reports that a limitation is not stated
clearly enough are welcome.
