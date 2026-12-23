#!/usr/bin/env bash
# Replay a minimal export of the eight theorems after the ordinary Lake build.
set -euo pipefail
cd -- "$(dirname -- "$0")/../lean"
out=$(mktemp -d "${TMPDIR:-.}/inversion-export.XXXXXXXX")
trap 'rm -f -- "$out"/{solution.ndjson,nanoda.json}; rmdir -- "$out"' EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env leanexport Fast.Main -- \
  Inv.RAM.exact_inversion_bound Inv.RAM.exact_word_inversion_bound \
  Inv.RAM.division_free_inversion_bound Inv.RAM.multiplication_free_inversion_bound \
  Inv.RAM.exact_word_inversion_vector Inv.RAM.multiplication_free_inversion_vector \
  Inv.RAM.offline_rectangle_bound Inv.RAM.every_fixed_loss > "$out/solution.ndjson"
leanchecker --from-export "$out/solution.ndjson"
con-ron --verified --jobs=2 "$out/solution.ndjson"
python3 -I -B - "$out" <<'PY'
from pathlib import Path
import json, sys
out = Path(sys.argv[1]).resolve()
cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
(out / "nanoda.json").write_text(json.dumps(dict(
    export_file_path=str(out / "solution.ndjson"),
    permitted_axioms=cfg["permitted_axioms"],
    unpermitted_axiom_hard_error=True,
    num_threads=2, nat_extension=True, string_extension=True,
)), encoding="utf-8")
PY
nanoda_bin "$out/nanoda.json"
echo "The minimal export passed Lean, con-ron and NanoDa."
