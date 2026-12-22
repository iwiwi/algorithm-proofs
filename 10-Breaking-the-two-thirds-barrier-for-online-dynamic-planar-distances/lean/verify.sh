#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ $# -gt 1 || ( $# == 1 && $1 != --full ) ]]; then
  echo "Usage: bash lean/verify.sh [--full]" >&2
  exit 2
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
lean --version | grep -F "version $(sed 's/.*:v//' lean-toolchain)"
lake build Planar Solution 2>&1 | tee "$tmp/build"
if grep -E 'warning:|declaration uses' "$tmp/build"; then exit 1; fi
check() { lake env lean -DwarningAsError=true "$@"; }
check Planar/HMain.lean
check Audit.lean | tee "$tmp/Audit"
for name in Challenge Solution; do
  cat "$name.lean" ../verification/Print.inc >"$tmp/$name.lean"
done
# Only the final statement in Challenge has an intentional placeholder.
lake env lean "$tmp/Challenge.lean" >"$tmp/Challenge"
head -n 1 "$tmp/Challenge" | grep -E 'warning: declaration uses .sorry.$'
tail -n +2 "$tmp/Challenge" >"$tmp/spec"
check "$tmp/Solution.lean" >"$tmp/proof"
diff -u "$tmp/spec" "$tmp/proof"
echo "The model ($(grep -c '^#print ' ../verification/Print.inc) printed declarations) and the full theorem type agree."
python3 ../verification/audit.py >"$tmp/Names.lean"
if [[ ${1:-} == --full ]]; then
  cat Challenge.lean > "$tmp/Helper.lean"
  printf '\n#print axioms Planar.SCPU.Heap.up_lt\n' >>"$tmp/Helper.lean"
  lake env lean "$tmp/Helper.lean" >"$tmp/Helper"
  check "$tmp/Names.lean" >"$tmp/Names"
  python3 ../verification/audit.py "$tmp/Names" "$tmp/Audit" "$tmp/Helper"
  check --run Dependencies.lean
fi
