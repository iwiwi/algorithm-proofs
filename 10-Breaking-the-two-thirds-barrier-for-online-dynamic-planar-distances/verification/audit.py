"""Regenerate the list of project theorems and audit a Lean log if supplied."""
from pathlib import Path
import re
import sys

theorems = []
files = set(Path("Planar").glob("*.lean"))
seen, todo = set(), [Path("Planar.lean")]
while todo:
    f = todo.pop()
    if f in seen:
        continue
    seen.add(f)
    for mod in re.findall(r"^(?:public )?import (\S+)", f.read_text(), re.M):
        if mod not in ("Std", "Init"):
            todo.append(Path(mod.replace(".", "/") + ".lean"))
if seen != files | {Path("Planar.lean")}:
    raise ValueError("Check root and extra modules", seen ^ files)
for filename in sorted(seen | {Path("Solution.lean"), Path("Challenge.lean")}):
    scope = []
    source = filename.read_text()
    if filename.name == "Challenge.lean":
        if source.count("  sorry\n") != 1 or not source.endswith(" := by\n  sorry\n\nend Planar.SCPU.Heap\n"):
            raise ValueError("Expected exactly one terminal Challenge placeholder")
        source = source.removesuffix("  sorry\n\nend Planar.SCPU.Heap\n")
    # Source hygiene. The real proof checks are Lean and #print axioms.
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|extern|ofReduceBool|ofReduceNat|skipKernelTC|run_tac|run_cmd|set_option(?! maxHeartbeats [0-9]+ in))\b"
    if re.search(forbidden, source):
        raise ValueError(f"Review disallowed proof marker in {filename}")
    if re.search(r"^\s*partial\s+def", source, re.M):
        raise ValueError(filename)
    if filename.name in {"Challenge.lean", "Solution.lean"}:
        continue
    for line in source.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif line.startswith("end ") and scope:
            assert scope.pop() == line.split()[1], (filename, line)
        else:
            match = re.match(r"^(?:@\[[^]]+\] )?(?:theorem|lemma) ([^\s(:{]+)", line)
            if match:
                theorems.append(".".join(scope+[match[1]]))
    assert not scope, filename

assert len(set(theorems)) == len(theorems)
text = "module\nimport Planar\n\n" + "".join(f"#print axioms {name}\n" for name in theorems)

if len(sys.argv) == 1:
    print(text, end="")
else:
    allowed = {"Classical.choice", "propext", "Quot.sound"}
    reports = {}
    for arg in sys.argv[1:]:
        log = Path(arg).read_text()
        for name, group in re.findall(
            r"'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log
        ):
            names = {x.strip() for x in group.split(",") if x.strip()}
            if not names <= allowed:
                raise ValueError((name, sorted(names-allowed)))
            reports[name] = names
    required = set(theorems) | {"Planar.SCPU.Heap.up_lt", "Planar.SCPU.Heap.online_distances"}
    if required - reports.keys():
        raise ValueError("Missing axiom reports", sorted(required-reports.keys())[:5])
    print(f"Checked {len(theorems)} named library theorem reports plus the comparison theorem and the Challenge helper.")
