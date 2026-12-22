#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in ''|--full) ;; *) echo "usage: bash verify.sh [--full]" >&2; exit 2;; esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p results
lean --version
lake build >results/build.txt 2>&1 || { tail -40 results/build.txt; exit 1; }
tail -1 results/build.txt
if grep -Ei 'warning:|error:' results/build.txt; then exit 1; fi
python3 -B scripts/source.py
python3 -B scripts/verify_contract.py
grep -F "ContractAudit.checked" results/Contract.txt
python3 -B scripts/verify_evaluators.py
lake env lean -DwarningAsError=true Audit.lean >results/audit.txt || { tail -40 results/audit.txt; exit 1; }
grep -F "Reach.Model.verified_planar" results/audit.txt
python3 -B scripts/source.py results/audit.txt
if [[ $* == --full ]]; then
  python3 -B scripts/axioms.py
  python3 -B scripts/verify_types.py
  lake env lean -DwarningAsError=true --run scripts/VerifyKernel.lean 2>&1 | tee results/replay.txt
  if grep -Ei 'PANIC|uncaught exception|error:' results/replay.txt; then exit 1; fi
  awk '$1 == "#check" && $2 !~ /^Reach\.Replay\./ && $2 != "Reach.Model.verified_exponent" {print $2}' Audit.lean >results/required.txt
  while IFS= read -r name; do
    grep -qxF "$name" results/ram-dependencies.txt || { echo "Missing dependency $name"; exit 1; }
  done <results/required.txt
  echo "Checked $(wc -l <results/required.txt) selected dependencies."
fi
