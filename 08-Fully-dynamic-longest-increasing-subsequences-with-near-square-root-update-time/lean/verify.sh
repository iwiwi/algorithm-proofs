#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in
  ''|--fresh) ;;
  *) echo 'usage: bash verify.sh [--fresh]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p .lake/reports
log=.lake/reports/build.txt
if ! lake build >"$log" 2>&1 || grep -E 'warning:|error:' "$log"; then
  tail -n 30 "$log" >&2
  exit 1
fi
tail -n 1 "$log"
python3 -I -S audit.py
if [[ $* == --fresh ]]; then
  lake env leanchecker --fresh Solution
  echo "PASS fresh kernel replay of Solution (including DynamicLIS.RamMain)"
fi
