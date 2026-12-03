#!/usr/bin/env bash
# Run every EngFacts example and check expected outcomes.
#
#   examples/run_all.sh            # all languages that are installed
#   SKIP="java rust" examples/run_all.sh
#
# Requires `lake exe cache get && lake build` at the repository root.
# Languages whose toolchain is missing are skipped (reported, not failed).
set -uo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export ENGFACTS_HOME="$(cd "$HERE/.." && pwd)"
CHECK="$ENGFACTS_HOME/scripts/engfacts-check"
SKIP="${SKIP:-}"
fail=0; summary=()

skip() { [[ " $SKIP " == *" $1 "* ]]; }
record() { summary+=("$1: $2"); if [[ "$2" == FAIL* ]]; then fail=1; fi; return 0; }

# 1. Certificate corpus: valid_* must verify, invalid_* must be rejected.
corpus_ok=PASS
while read -r line; do
  file=$(sed -E 's/.*"file":"([^"]*)".*/\1/' <<<"$line")
  ok=$([[ "$line" == *'"ok":true'* ]] && echo true || echo false)
  case "$(basename "$file")" in
    valid_*)   [[ $ok == true ]]  || { echo "expected VERIFIED: $file"; corpus_ok=FAIL; } ;;
    invalid_*) [[ $ok == false ]] || { echo "expected REJECTED: $file"; corpus_ok=FAIL; } ;;
  esac
done < <("$CHECK" --json "$HERE"/certificates/*.json)
record corpus "$corpus_ok"

# 2. Language examples (each exits 0 iff original verified and tampered rejected).
if ! skip python && command -v python3 >/dev/null; then
  (cd "$HERE/python" && python3 warren_truss.py 4 >/dev/null) && record python PASS || record python FAIL
else record python SKIPPED; fi

if ! skip python && command -v python3 >/dev/null; then
  (cd "$HERE/python" && python3 truss_stability.py >/dev/null) && record python-stability PASS || record python-stability FAIL
else record python-stability SKIPPED; fi

if ! skip python && command -v python3 >/dev/null; then
  (cd "$HERE/python" && python3 lyapunov.py >/dev/null) && record python-lyapunov PASS || record python-lyapunov FAIL
  (cd "$HERE/python" && python3 lyapunov_continuous.py >/dev/null) && record python-ctlyapunov PASS || record python-ctlyapunov FAIL
  (cd "$HERE/python" && python3 pipe_network.py >/dev/null) && record python-pipes PASS || record python-pipes FAIL
  (cd "$HERE/python" && python3 truss_design.py >/dev/null) && record python-design PASS || record python-design FAIL
  (cd "$HERE/python" && python3 dc_power_flow.py >/dev/null) && record python-dcflow PASS || record python-dcflow FAIL
  (cd "$HERE/python" && python3 vibration.py >/dev/null) && record python-vibration PASS || record python-vibration FAIL
  (cd "$HERE/python" && python3 forced_vibration.py >/dev/null) && record python-forced PASS || record python-forced FAIL
  (cd "$HERE/python" && python3 vibration_decay.py >/dev/null) && record python-decay PASS || record python-decay FAIL
  (cd "$HERE/python" && python3 cash_flow.py >/dev/null) && record python-cash_flow PASS || record python-cash_flow FAIL
  (cd "$HERE/python" && python3 k_eff.py >/dev/null) && record python-k-eff PASS || record python-k-eff FAIL
  (cd "$HERE/python" && python3 nuclear_validation.py >/dev/null) && record python-nuclear-validation PASS || record python-nuclear-validation FAIL
  (cd "$HERE/python" && python3 nuclear_plant.py >/dev/null) && record python-nuclear-plant PASS || record python-nuclear-plant FAIL
  (cd "$HERE/python" && python3 worker_dose.py >/dev/null) && record python-worker-dose PASS || record python-worker-dose FAIL
  (cd "$HERE/python" && python3 equilibrium.py >/dev/null) && record python-equilibrium PASS || record python-equilibrium FAIL
  (cd "$HERE/python" && python3 digital_controller.py >/dev/null) && record python-digital_controller PASS || record python-digital_controller FAIL
else record python-lyapunov SKIPPED; fi

if ! skip cpp && command -v "${CXX:-g++}" >/dev/null; then
  (cd "$HERE/cpp" && make -s warren_truss && ./warren_truss 4 >/dev/null) && record cpp PASS || record cpp FAIL
else record cpp SKIPPED; fi

if ! skip fortran && command -v "${FC:-gfortran}" >/dev/null; then
  (cd "$HERE/fortran" && make -s FC="${FC:-gfortran}" warren_truss && ./warren_truss 4 >/dev/null) && record fortran PASS || record fortran FAIL
else record fortran SKIPPED; fi

if ! skip java && command -v java >/dev/null; then
  (cd "$HERE/java" && java WarrenTruss.java 4 >/dev/null) && record java PASS || record java FAIL
else record java SKIPPED; fi

if ! skip rust && command -v cargo >/dev/null; then
  (cd "$HERE/rust" && cargo run -q --release -- 4 >/dev/null) && record rust PASS || record rust FAIL
else record rust SKIPPED; fi

printf '%s\n' "${summary[@]}"
exit $fail
