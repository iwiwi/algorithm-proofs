#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
for x in ordinary fine; do
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "../verification/${x}_emit.lean" |
    python3 -B -S "../verification/${x}_check.py"
done
