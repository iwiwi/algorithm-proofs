#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} PYTHONDONTWRITEBYTECODE=1
case "$*" in
  ''|--extended) ;;
  *) echo 'usage: bash verify/replay.sh [--extended]' >&2; exit 2 ;;
esac
(cd ../lean && lake build)
python3 -I -S check-instructions.py
python3 -E -s -S -B online.py "$@"
python3 -E -s -S -B device.py "$@"
python3 -E -s -S -B physical.py "$@"
cd ../lean
lake env lean -Dexperimental.module=true --trust=0 -j2 -M4096 -DwarningAsError=true --run ../verify/FormatCheck.lean
