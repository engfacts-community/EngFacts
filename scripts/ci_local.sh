#!/usr/bin/env bash
# Build, test, lint and audit Englib, as the Lean CI job does.
# Used on the shared workhorse (see ~/.claude/CLAUDE.md); runnable anywhere.
# Installs elan into $ELAN_HOME (default: ./.elan) if `lake` is missing.
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_HOME="${ELAN_HOME:-$PWD/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"
if ! command -v lake >/dev/null; then
  for attempt in 1 2 3 4 5; do  # GitHub downloads fail transiently now and then
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none && break
    sleep $((attempt * 10))
  done
fi
python3 scripts/mk_all.py --check
python3 scripts/check_layers.py
python3 scripts/classification.py --check
python3 scripts/check_guide.py
# Rebuild Englib itself from scratch (cheap): copies made with `tar` (e.g.
# `aec sync`) keep file times that can make Lake reuse stale .olean files.
rm -rf .lake/build/lib/lean/Englib .lake/build/lib/lean/Englib.* \
  .lake/build/ir/Englib .lake/build/ir/Englib.* \
  .lake/build/lib/lean/Tests .lake/build/ir/Tests
lake exe cache get
lake build --wfail
lake test
for f in CheckCert.lean scripts/CheckAxioms.lean; do
  lake env lean -DwarningAsError=true -Dweak.linter.mathlibStandardSet=true "$f"
done
lake env lean scripts/Lint.lean
lake env lean --run scripts/CheckAxioms.lean
echo "ci_local: all checks passed"
