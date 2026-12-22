#!/usr/bin/env bash
# Use only with trusted sources, starting from a fresh checkout.
# The two modules are built separately and never imported together.
set -euo pipefail
case "$*" in
  ''|--inadvisably-no-sandbox) ;;
  *) echo 'usage: bash recheck.sh [--inadvisably-no-sandbox]' >&2; exit 2 ;;
esac
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build Challenge Solution
lake env leanchecker --fresh Solution

# The order used by Lake/CLI/Check.lean in the pinned Lean release,
# including the primitives which Comparator checks alongside the theorem.
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  RangeMode.static_mode propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
for mod in Challenge Solution; do
  lake env leanexport "$mod" -- "${targets[@]}" > "$out/$mod.ndjson"
done
lake comparator "$@" --config comparator.json \
  --challenge-from-export "$out/Challenge.ndjson" \
  --solution-from-export "$out/Solution.ndjson"
con-ron --jobs=2 --verified "$out/Solution.ndjson"
