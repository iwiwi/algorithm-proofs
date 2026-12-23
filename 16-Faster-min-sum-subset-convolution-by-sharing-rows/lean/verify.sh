#!/usr/bin/env bash
# Check the statement and proof in a fresh, dependency-free Lake directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in
  ''|--fresh|--full|--full-local) ;;
  *) echo 'usage: bash verify.sh [--fresh|--full|--full-local]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-2}"
root="$PWD"
check="$root/../verification/check.py"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/check.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/src" "$out/tmp"
export TMPDIR="$out/tmp"
python3 -I -S "$check" sources
cp -R Convolution Audit.lean Examples.lean Challenge.lean Solution.lean \
  lean-toolchain lakefile.toml lake-manifest.json comparator.json "$out/src/"
if [[ $* == --full || $* == --full-local ]]; then
  # Comparator must start before any Lake state exists in its own project.
  cp -R "$out/src" "$out/compare"
fi
cd "$out/src"
lean --version
lake build >"$out/build.log" 2>&1 || { tail -n 60 "$out/build.log" >&2; exit 1; }
tail -n 1 "$out/build.log"
lake build Challenge
cmp lake-manifest.json "$root/lake-manifest.json"
lake env lean Audit.lean | tee "$out/audit.log"
python3 -I -S "$check" audit "$out/audit.log"
if [[ -n "$*" ]]; then
  lake env lean -s65536 --run Examples.lean
  lake env leanchecker --fresh Solution
  echo 'Fresh Lean replay passed.'
  for mod in Challenge Solution; do
    lake env leanexport "$mod" -- MSSC.min_sum_subset_convolution MSSC.low_space_convolution MSSC.convolution_with_witnesses MSSC.batched_convolution MSSC.streamed_convolution MSSC.batched_with_witnesses MSSC.quadratic_bit_convolution MSSC.blockwise_convolution MSSC.digit_convolution MSSC.quasilinear_convolution MSSC.linear_precision_convolution MSSC.additive_convolution MSSC.tradeoff_convolution >"$out/$mod.ndjson"
  done
  con-ron --verified --jobs=2 --compare "$out/Challenge.ndjson" "$out/Solution.ndjson"
fi
if [[ $* == --full || $* == --full-local ]]; then
  cd "$out/compare"
  test ! -e .lake
  flags=(--paranoid --json)
  if [[ $* == --full-local ]]; then
    flags+=(--inadvisably-no-sandbox)
  fi
  lake comparator "${flags[@]}" >"$out/result.json" || { tail -c 4096 "$out/result.json" >&2; exit 1; }
  python3 -I -S "$check" comparator "$out/result.json"
fi
