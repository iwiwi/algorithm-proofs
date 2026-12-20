#!/usr/bin/env bash
# By default verify all 1,205 jobs. --smoke runs one inexpensive job.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
args=()
case "$*" in
  '') ;;
  --smoke) args=(1204 1205) ;;
  *) echo 'usage: bash verify/run.sh [--smoke]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
echo '21fe9b46dd4b75c0e9a78e96749856b2c3008281f66ce288eab2573b1b496372  data/walk.txt.xz' | sha256sum -c -
xz -dc data/walk.txt.xz > "$out/walk.txt"
(cd "$out" && echo 'd1398ad763344d2589c95c5e8415cee5dc5aa34eb82a528d5cda76d3a7543c30  walk.txt' | sha256sum -c -)
python3 -B verify/constants.py "$out/walk.txt"
g++ -Wall -Wextra -O3 -std=c++17 -march=native -fopenmp \
    -fsanitize=signed-integer-overflow,shift,integer-divide-by-zero,bounds,builtin \
    -fno-sanitize-recover=all verify/walk.cpp -o "$out/walk"
export OMP_WAIT_POLICY=PASSIVE
: "${OMP_NUM_THREADS:=10}"
export OMP_NUM_THREADS
"$out/walk" "$out/walk.txt" "${args[@]}" | tee "$out/log"
if (( ${#args[@]} )); then
  grep -qx 'PARTIAL CHECK' "$out/log"
else
  grep -qx '1205 slabs 2200567064 cells 43701684832 planes 246379013934 samples' "$out/log"
  grep -qx 'ALL SLABS VERIFIED' "$out/log"
fi

