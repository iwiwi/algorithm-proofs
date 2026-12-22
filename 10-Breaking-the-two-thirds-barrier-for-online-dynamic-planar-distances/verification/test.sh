#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 --version
(cd ../lean && lake build Planar.HMain)
python3 -m tests.repair --seed 1205023 --scale 7 >"$tmp/a"
python3 -m tests.repair --seed 481975 --scale 4 >"$tmp/b"
python3 - "$tmp/a" "$tmp/b" <<'PY'
import sys
from collections import Counter
from pathlib import Path
import json
total = Counter()
for path in sys.argv[1:]:
    data = json.loads(Path(path).read_text())
    print("Passed seed", data["seed"], "scale", data["scale"])
    total.update(data["statistics"])
for field in ("scenarios", "assignments", "increases", "decreases", "same",
              "ordered_queries", "finite", "unreachable", "zero_off_diagonal",
              "private_occurrence_labels", "broken_paths", "meeting_checks",
              "alarm_checks", "interior_only_hits", "nonselected_explicit",
              "temporary_warm", "hidden_splits", "saved_by_overlay", "restarts"):
    print(field, total[field])
PY
python3 -m tests.heap_input | (cd ../lean && lake env lean --run ../verification/heap-check.lean)
(cd ../lean && lake env lean --run ../verification/device.lean)
