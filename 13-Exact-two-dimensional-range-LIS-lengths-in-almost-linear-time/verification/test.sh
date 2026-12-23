#!/usr/bin/env bash
# Three independent test levels. Run from any directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [[ $# == 0 ]]; then
  python3 -B examples.py
  python3 -B check.py --through 5 --internal 5
  python3 -B check.py --mode accelerated --through 5 --internal 5
  python3 -B check.py --mode packet --through 5 --internal 5
  python3 -B check.py --mode collisions --through 5 --internal 5
  python3 -B check.py --mode reporting --through 5 --internal 4
  exit
fi
if [[ $# -lt 2 || ( $1 != source && $1 != word ) ]]; then
  printf '%s\n' 'Usage: bash test.sh [source|word scheme [test options]]' >&2
  exit 2
fi
kind=$1
scheme=$2
shift 2
case "$scheme" in
  all) schemes=(batch slabs static middle quick wide star accelerated accelerated-star packet packet-regular capped report report-regular report-capped) ;;
  batch|slabs|static|middle|quick|wide|star|accelerated|accelerated-star|packet|packet-regular|capped|report|report-regular|report-capped) schemes=("$scheme") ;;
  *) printf '%s\n' "Unknown scheme $scheme" >&2; exit 2 ;;
esac
scratch=$(mktemp -d "$PWD/test.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
if [[ $kind == source ]]; then
  cpp=interpreter.cpp
  cases=check_program.py
else
  cpp=words.cpp
  cases=check_words.py
fi
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -pedantic "$cpp" -o "$scratch/vm"
(cd ../lean && lake build Solution)
for entry in "${schemes[@]}"; do
  printf '%s\n' "Checking $kind program $entry"
  (cd ../lean && lake env lean --run ../verification/Export.lean "$kind" "$entry") > "$scratch/program"
  opts=()
  if [[ $entry == slabs ]]; then
    opts+=(--slabs)
  elif [[ $entry == report* ]]; then
    opts+=(--report)
    if [[ $kind == word && $entry == report ]]; then
      opts+=(--star)
    elif [[ $kind == word && $entry == report-capped ]]; then
      opts+=(--capped)
    fi
  elif [[ $kind == source && $entry != batch ]]; then
    opts+=(--static)
  elif [[ $kind == word && $entry == packet ]]; then
    opts+=(--packet --star)
  elif [[ $kind == word && $entry == packet-regular ]]; then
    opts+=(--packet)
  elif [[ $kind == word && $entry == capped ]]; then
    opts+=(--packet --capped)
  elif [[ $kind == word && ( $entry == wide || $entry == accelerated ) ]]; then
    opts+=(--wide)
  elif [[ $kind == word && ( $entry == star || $entry == accelerated-star ) ]]; then
    opts+=(--star)
  fi
  python3 -B "$cases" "$scratch/vm" "$scratch/program" "${opts[@]}" "$@"
done
