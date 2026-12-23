#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in
  ''|--fresh) ;;
  *) echo 'Run bash verify.sh [--fresh]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 -I -B ../verification/audit.py sources
lake build
lake build Challenge
python3 -I -B ../verification/audit.py proof
if [[ $* == --fresh ]]; then
  lake env leanchecker --fresh Fast.Main
  echo "Fresh kernel replay passed."
fi
