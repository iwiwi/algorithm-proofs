#!/usr/bin/env bash
# Run from anywhere. All binaries and generated C files live in a temporary directory.
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
out=$(mktemp -d "${TMPDIR:-$PWD}/diameter.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
lake build Diameter:static
for h in machine period phase hub profiles compact; do
  lake env lean -R .. -c "$out/$h.c" "../verification/$h.lean"
  lake env leanc -O1 -o "$out/$h" "$out/$h.c" .lake/build/lib/libdiameter_Diameter.a
done
cd ../verification/tests
python3 -B lean_machine.py --executable "$out/machine" --cases 560 --seed 98107
python3 -B lean_period.py --executable "$out/period" --cases 435 --seed 19282
python3 -B lean_phase.py --executable "$out/phase" --machine "$out/machine" --cases 402 --seed 285742
python3 -B lean_bands.py --executable "$out/machine" --cases 257 --seed 336337
python3 -B lean_hub.py --executable "$out/hub" --machine "$out/machine" --cases 375 --nested 186 --seed 656072
python3 -B lean_profiles.py --executable "$out/profiles" --cases 218 --seed 14630
python3 -B lean_compact.py --executable "$out/compact" --cases 18 --row-cases 8 --max-row-size 18 --seed 712460
