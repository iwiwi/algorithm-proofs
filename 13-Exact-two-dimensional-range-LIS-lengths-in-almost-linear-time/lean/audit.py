"""Local cross-checks for this package. Comparator checks the elaborated statements."""

import json
import re
import subprocess
from pathlib import Path


LEAN = Path(__file__).resolve().parent
PROJECT = LEAN.parent if (LEAN.parent / "verification" / "Export.lean").is_file() else LEAN
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    "RangeLIS.range_lis",
    "RangeLIS.static_range_lis",
    "RangeLIS.accelerated_range_lis",
    "RangeLIS.packet_range_lis",
    "RangeLIS.constant_range_lis",
    "RangeLIS.reporting_range_lis",
    "RangeLIS.output_linear_range_lis",
    "RangeLIS.range_lis_space"
]
FORBIDDEN = re.compile(
    r"\b(sorryAx|admit|axiom|native_decide|ofReduceBool|ofReduceNat|unsafe|noncomputable|"
    r"implemented_by|extern|run_cmd|run_elab|initialize|elab_rules|set_option|partial\s+def|opaque)\b"
)


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def physical_lines(s):
    return s.count("\n") + int(bool(s) and not s.endswith("\n"))


def normal(s):
    return " ".join(s.split())


def read(name):
    return (LEAN / name).read_text(encoding="utf-8")


def source_files(path):
    for p in sorted(path.iterdir()):
        if p.name in {".git", ".lake"}:
            continue
        require(not p.is_symlink(), f"Unexpected symlink {p}")
        if p.is_dir():
            yield from source_files(p)
        elif p.suffix == ".lean":
            yield p


def inspect():
    config = json.loads(read("comparator.json"))
    require(config == {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": TARGETS,
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }, "Comparator configuration changed")
    require(not json.loads(read("lake-manifest.json"))["packages"], "Unexpected dependencies")
    paths = list(source_files(PROJECT))
    raw = subprocess.check_output(["lean", "--deps-json", *map(str, paths)], cwd=LEAN)
    results = json.loads(raw)["imports"]
    require(len(paths) == len(results), "Incomplete module header scan")
    deps, units = {}, {}
    longest = 0
    for path, info in zip(paths, results):
        source = path.read_bytes().decode("utf-8")
        size = physical_lines(source)
        longest = max(size, longest)
        require(size <= 10000, f"Line limit exceeded in {path.name}")
        require(not info["errors"] and info["result"]["isModule"], f"Invalid module {path}")
        imports = {a["module"] for a in info["result"]["imports"]} - {"Init"}
        if not path.is_relative_to(LEAN):
            require(path == PROJECT / "verification" / "Export.lean", f"Unexpected file {path}")
            require(imports == {"RangeLIS.RecoveryCost", "RangeLIS.Peak"}, "Unexpected exporter imports")
            require(not re.search(r"\bsorry\b", source) and not FORBIDDEN.search(source),
                    "Review exporter source tokens")
            continue
        name = ".".join(path.relative_to(LEAN).with_suffix("").parts)
        deps[name] = imports
        units[name] = source
        if name == "Challenge":
            require(len(source.encode()) <= 102400 and size <= 1000, "Oversized Challenge")
            require(imports == {"Std"}, "Challenge must stand alone")
            require(len(re.findall(r"\bsorry\b", source)) == len(TARGETS), "Unexpected holes")
        else:
            require(not re.search(r"\bsorry\b", source), f"Unexpected hole in {name}")
        # A conservative text scan, including comments. The kernel checks actual terms.
        hit = FORBIDDEN.search(source)
        require(not hit, f"Review source tokens in {name} at {hit}")
    pending, visited = ["Solution"], set()
    while pending:
        module = pending.pop()
        if module in visited or module == "Std":
            continue
        require(module in deps and module not in {"Audit", "Challenge"}, f"Unexpected import {module}")
        visited.add(module)
        pending.extend(deps[module])
    require(visited == set(deps) - {"Audit", "Challenge"}, "Unused or missing solution modules")
    c = units["Challenge"]
    proof = normal("\n".join(units[m] for m in sorted(visited)))
    declarations = re.findall(r"^(?:inductive |structure |def ).+?(?=\n\n)", c, re.M | re.S)
    require(len(declarations) == 91, "Check the inventory of model declarations")
    for decl in declarations:
        require(normal(decl) in proof, f"Unmatched declaration {decl.splitlines()[0]}")
    goals = re.findall(r"^theorem .+?:= by(?=\n  sorry\b)", c, re.M | re.S)
    require(["RangeLIS." + g.split()[1] for g in goals] == TARGETS, "Wrong statements")
    for goal in goals:
        require(normal(goal) in normal(units["Solution"]), f"Statement drift in {goal.split()[1]}")
    print(f"Scanned {len(paths)} Lean sources, longest {longest} lines, {len(visited)} proof modules")
    print(f"Matched {len(declarations)} model declarations and {len(goals)} theorem headers")


def check_axioms():
    output = subprocess.check_output(["lake", "env", "lean", "Audit.lean"], cwd=LEAN, text=True)
    print(output, end="")
    expected = set(re.findall(r"^#print axioms (\S+)$", read("Audit.lean"), re.M))
    found = {}
    for name, group in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        axioms = {s.strip() for s in group.split(",") if s.strip()}
        require(axioms <= PERMITTED, f"Unexpected axioms for {name}")
        found[name] = axioms
    require(set(TARGETS) <= expected == set(found), "Missing axiom checks")
    print(f"Axiom audit passed for {len(found)} declarations")


if __name__ == "__main__":
    inspect()
    check_axioms()
