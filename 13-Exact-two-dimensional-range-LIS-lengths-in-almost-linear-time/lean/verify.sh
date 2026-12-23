#!/usr/bin/env bash
# Check the solution, the independent statements and the full proof library.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --fresh ) ]]; then
  printf '%s\n' "Usage: bash verify.sh [--fresh]" >&2
  exit 2
fi
lake build
lake build Challenge
python3 -B audit.py
lake env leanchecker -v RangeLIS Solution
if [[ ${1:-} == --fresh ]]; then
  lake env leanchecker -v --fresh Solution
  # Export the eight targets together with the Lean 4.37 primitive declarations.
  targets=(
    Quot Quot.mk Quot.lift Quot.ind
    RangeLIS.range_lis RangeLIS.static_range_lis RangeLIS.accelerated_range_lis RangeLIS.packet_range_lis
    RangeLIS.constant_range_lis RangeLIS.reporting_range_lis RangeLIS.output_linear_range_lis
    RangeLIS.range_lis_space
    propext Classical.choice Quot.sound
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
  )
  scratch=$(mktemp -d .lake/replay.XXXXXXXX)
  trap 'rm -rf -- "$scratch"' EXIT
  lake env leanexport Solution -- "${targets[@]}" > "$scratch/solution.ndjson"
  lake env con-ron --verified --jobs=2 "$scratch/solution.ndjson"
fi
printf '%s\n' "Build, local statement checks, axiom audit and kernel replay passed."
