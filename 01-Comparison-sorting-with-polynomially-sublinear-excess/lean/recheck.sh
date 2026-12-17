#!/usr/bin/env bash
# Linux, with bubblewrap. Run ./verify.sh first.
# A new file path as an optional argument retains the NDJSON export.
set -euo pipefail
if (( $# > 1 )); then echo "usage: $0 [new-export.ndjson]" >&2; exit 2; fi
if (( $# == 0 )); then
  out=$(mktemp)
  trap 'unlink -- "$out"' EXIT
else
  case "$1" in
    /*) out=$1 ;;
    *) out=$PWD/$1 ;;
  esac
  if [[ -e "$out" || -L "$out" ]]; then echo "Refusing to overwrite $out" >&2; exit 1; fi
  set -o noclobber
fi
cd -- "$(dirname -- "$0")"
lake env leanexport Sorting -- \
  Sorting.Pooling.produce \
  Sorting.Pooling.achieved \
  Sorting.Pooling.constant_pos \
  ComparisonSorting.power_bound \
  ComparisonSorting.power_insertion \
  Sorting.Pooling.power_excess \
  Sorting.Pooling.code_bound \
  ComparisonSorting.power_solution \
  ComparisonSorting.power_extension \
  FiniteSorting.power_solution \
  Sorting.Live.Board.execute \
  Sorting.Live.available \
  Sorting.Live.bound \
  Sorting.Live.excess \
  ComparisonSorting.live_bound \
  ComparisonSorting.live_insertion \
  ComparisonSorting.live_solution \
  ComparisonSorting.live_extension \
  ExactSorting.live_bound \
  ExactSorting.live_code \
  FiniteSorting.live_solution \
  ComparisonSorting.solution ComparisonSorting.all_n \
  ComparisonSorting.minimum ComparisonSorting.optimal_iff \
  ComparisonSorting.exact_excess ComparisonSorting.bound \
  ComparisonSorting.Manuscript.bounds ComparisonSorting.Manuscript.main \
  ComparisonSorting.Manuscript.corollary \
  Sorting.power_saving Sorting.uniform_sort Sorting.uniform_excess \
  Sorting.Steady.round Sorting.Direct.supplies Sorting.Supplied.accelerate Sorting.Fine.rate \
  Sorting.info_eq Sorting.Correct.lower Sorting.info_le_S Sorting.attained Sorting.S_le \
  FiniteSorting.minimum FiniteSorting.equivalence FiniteSorting.certificate \
  ComparisonSorting.insertion_one Sorting.paired Sorting.extend_one \
  ExactSorting.search_iff ExactSorting.optimal ExactSorting.sort_spec \
  ExactSorting.all_n ExactSorting.optimal_bits \
  ExactSorting.certificate > "$out"
lake check --from-export="$out" --paranoid --json
