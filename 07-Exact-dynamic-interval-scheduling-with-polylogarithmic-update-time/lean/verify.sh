#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
unset LEAN_PATH LEAN_SRC_PATH
case "$*" in
  ''|--fresh) ;;
  *) echo 'usage: bash verify.sh [--fresh]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
if [[ "$*" == --fresh ]]; then
  mkdir "$out/check"
  cp -R Interval *.lean lakefile.toml lean-toolchain lake-manifest.json audit.py "$out/check/"
  cd "$out/check"
fi
if grep -nwE 'sorry|admit|unsafe|axiom|native_decide|implemented_by|extern|skipKernelTC' *.lean Interval/*.lean; then
  echo "Review proof bypasses" >&2; exit 1
fi
lake build
flags=(-Dexperimental.module=true --trust=0 -j2 -M4096 -DwarningAsError=true)
if [[ "$*" == --fresh ]]; then
  export LEAN_PATH="$PWD/.lake/build/lib/lean"
  for f in Interval/*.lean Interval.lean Challenge.lean Solution.lean; do
    echo "Checking $f"
    lean "${flags[@]}" "$f"
  done
  unset LEAN_PATH
fi
lake env lean "${flags[@]}" Audit.lean | tee "$out/selected"
# Lean 4.24 requires a separate non-module driver for #print axioms.
{
  echo 'import Solution'
  echo 'open Interval Interval.Live'
  awk '/^#check / { print "#print axioms " $2 }' Audit.lean
} > "$out/Selected.lean"
lake env lean "${flags[@]}" "$out/Selected.lean" | tee -a "$out/selected"
python3 -I -S audit.py "$out/All.lean"
lake env lean "${flags[@]}" "$out/All.lean" > "$out/all"
python3 -I -S audit.py "$out/All.lean" "$out/all" "$out/selected"
