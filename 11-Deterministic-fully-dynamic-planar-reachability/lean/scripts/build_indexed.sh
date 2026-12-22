#!/usr/bin/env bash
# Test-only evaluator. Build from the very same Reach objects as checkPoll.
set -euo pipefail
cd "$(dirname "$0")/.."

export LEAN_NUM_THREADS=1
dest=results/indexed
mkdir -p "$dest"
lake build checkPoll >"$dest/build.txt" 2>&1 || { tail -40 "$dest/build.txt"; exit 1; }
tail -1 "$dest/build.txt"
lake env lean scripts/IndexedPoll.lean > "$dest/check.txt" || { tail -40 "$dest/check.txt"; exit 1; }
python3 -B - <<'PY'
import re
from pathlib import Path

d = Path("results/indexed")
source = Path("scripts/IndexedPoll.lean").read_text()
out = (d/"check.txt").read_text()
names = ["IndexedPoll." + n for n in re.findall(r"^theorem (\w+)", source, re.M)]
assert names and names[-1] == "IndexedPoll.legal_answers"
assert names == re.findall(r"^#check (\S+)$", source, re.M)
assert names == re.findall(r"^#print axioms (\S+)$", source, re.M)
assert "error:" not in out and "warning:" not in out
seen, axioms = [], set()
for line in out.splitlines():
    if line.startswith("'"):
        hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        assert hit, line
        seen.append(hit[1])
        if hit[2]:
            axioms.update(hit[2].split(", "))
assert names == seen
assert axioms <= {"propext", "Quot.sound", "Classical.choice"}
for n in names:
    assert any(q.startswith(n + " ") for q in out.splitlines()), n
print("Indexed test evaluator", len(names), "types and axiom reports", sorted(axioms))
# Preserve the parser and serializer used by the reference driver verbatim.
original = Path("scripts/LeanPoll.lean").read_text()
io = original[original.index("open Reach Alg Process"):]
for old, new in [("Replay.init n A", "IndexedPoll.init n A"),
                 ("Replay.runCommands x U", "IndexedPoll.runCommands x U"),
                 ("{x.c.h}", "{x.D.c.h}")]:
    assert io.count(old) == 1
    io = io.replace(old, new)
(d/"IndexedMain.lean").write_text(source + "\n" + io)
PY
lake env lean -c "$dest/IndexedMain.c" "$dest/IndexedMain.lean" > "$dest/compiled.txt" || {
    tail -40 "$dest/compiled.txt"
    exit 1
}
cmp "$dest/check.txt" "$dest/compiled.txt"
lake env leanc -O2 -o "$dest/commands" "$dest/IndexedMain.c" .lake/build/ir/Reach/*.c.o.export
echo "Indexed evaluator is $dest/commands"
