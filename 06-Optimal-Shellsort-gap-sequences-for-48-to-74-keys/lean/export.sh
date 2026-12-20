#!/usr/bin/env bash
# Recreate the two exports for the pinned Lean 4.37.0 comparison target.
# No project inputs are needed beyond this source tree.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lake build Challenge Solution
dest="$PWD/.lake/exports"
if [[ -e "$dest" ]]; then
    echo "Output directory already exists. Use a fresh build directory." >&2
    exit 1
fi
out=$(mktemp -d "$PWD/.lake/.export-XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
export TMPDIR="$out"
roots=(
    Quot Quot.mk Quot.lift Quot.ind
    Shellsort.optimal48 propext Classical.choice Quot.sound
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
    String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
    optParam autoParam semiOutParam outParam
)
for mod in Challenge Solution; do
    lake env leanexport "$mod" -- "${roots[@]}" >"$out/$mod.ndjson"
done
cat >"$out/nanoda.json" <<'CONFIG'
{
  "export_file_path": "Solution.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "use_stdin": false,
  "unpermitted_axiom_hard_error": false,
  "num_threads": 4,
  "nat_extension": true,
  "string_extension": true
}
CONFIG
mv -- "$out" "$dest"
(cd "$dest" && sha256sum Challenge.ndjson Solution.ndjson)
