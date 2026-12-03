## Summary

<!-- What does this add or change, in engineering terms? -->

## Statements added or changed

<!-- List new/changed public theorems and definitions. Reviewers focus here:
     a wrong or misleading statement is worse than a missing one. -->

## Checklist

- [ ] `lake build --wfail` and `lake test` pass (Mathlib style linters run on every build)
- [ ] `lake env lean scripts/Lint.lean` is clean; `python3 scripts/mk_all.py` run if files were added
- [ ] the module is in the right folder (`Core` or its group, with its field in `docs/classification.json`, see [docs/organization.md](../docs/organization.md)); `python3 scripts/check_layers.py` passes
- [ ] no `sorry` / `admit` / `native_decide`
- [ ] module docstring follows [docs/organization.md](../docs/organization.md) (main definitions, main statements, implementation notes, references, tags)
- [ ] every definition and theorem has a docstring stating meaning, assumptions and limitations
- [ ] tests added in `Tests/`
- [ ] docs / CHANGELOG updated; DISCLAIMER updated if the scope of a claim changed
- [ ] certificate format changes reflected in `docs/certificate-format.md`, the schema and all examples
- [ ] commits signed off (`git commit -s`, Developer Certificate of Origin)
