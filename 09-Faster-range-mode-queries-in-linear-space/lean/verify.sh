#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$*" in ''|--full) ;; *) echo 'usage: bash verify.sh [--full]' >&2; exit 2 ;; esac
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
lake build >"$out/build" 2>&1 || { tail -40 "$out/build"; exit 1; }
tail -1 "$out/build"
python3 -I -S ../verification/source.py
strict=(lake env lean -DautoImplicit=false -DwarningAsError=true)
"${strict[@]}" Dependencies.lean
"${strict[@]}" Audit.lean >"$out/audit" || { tail -40 "$out/audit"; exit 1; }
sed -n '1,/^RangeMode.AG.ordinary_online/p' "$out/audit"
grep -F "'RangeMode.AG.range_mode' depends on axioms:" "$out/audit"
for x in Challenge Solution; do
  # Elide only the audited statement stub in the strict print comparison.
  sed '/^\/-- Uniform exact online range mode/,/^  sorry$/d' "$x.lean" > "$out/$x.lean"
  cat ../verification/Print.inc >> "$out/$x.lean"
  "${strict[@]}" "$out/$x.lean" >"$out/$x.txt" || { tail -30 "$out/$x.txt"; exit 1; }
done
diff -u "$out/Challenge.txt" "$out/Solution.txt"
echo "Statement and model printouts agree."
cat Solution.lean > "$out/Proof.lean"
echo '#print axioms RangeMode.static_mode' >> "$out/Proof.lean"
"${strict[@]}" "$out/Proof.lean" > "$out/solution"
cat "$out/solution"
python3 -I -S - "$out/audit" "$out/solution" <<'PY'
import re, sys, pathlib
for file, target in zip(sys.argv[1:], ['RangeMode.AG.range_mode','RangeMode.static_mode']):
    data = pathlib.Path(file).read_text()
    matches = re.findall(r"'(\S+)' depends on axioms:\s*\[([^]]*)\]", data)
    if target not in dict(matches):
        raise ValueError(target)
    for name, axioms in matches:
        if set(map(str.strip, axioms.split(','))) - {'propext','Classical.choice','Quot.sound'}:
            raise ValueError(name)
PY
if [[ $* == --full ]]; then
  python3 -I -S ../verification/audit.py > "$out/All.lean"
  "${strict[@]}" "$out/All.lean" > "$out/all.txt"
  python3 -I -S ../verification/audit.py "$out/all.txt"
fi
