#!/usr/bin/env bash
# Local proof checks. Start from a clean directory with Lean 4.37.0 available.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in
  ''|--fresh) ;;
  *) echo 'usage: bash verify.sh [--fresh]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
if ! lake build Coord > "$out/build" 2>&1; then
  tail -n 80 "$out/build" >&2
  exit 1
fi
tail -n 1 "$out/build"
lake env lean Audit.lean | tee "$out/axioms"
python3 -I -S - "$out/axioms" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text(encoding="utf-8")
found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", s)
wanted = {"Coordinated.lower_bound", "Coordinated.many_disagreements", "Coordinated.funded"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(found) != len(wanted) or {name for name,_ in found} != wanted:
    sys.exit("incomplete axiom report")
for name, terms in found:
    if not {t.strip() for t in terms.split(",")} <= allowed:
        sys.exit("unexpected axiom in " + name)
print("PASS for both statements and the coordinated-run lemma")
PY
if [[ $* == --fresh ]]; then
  lake env leanchecker --fresh Coord.Bound
  echo "PASS for fresh kernel replay"
fi
