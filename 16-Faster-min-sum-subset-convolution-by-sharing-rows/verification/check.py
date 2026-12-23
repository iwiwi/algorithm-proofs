"""Supplementary checks for the packaged Lean sources and verification reports."""

import json
from pathlib import Path
import re
import subprocess
import sys

THEOREMS = ["MSSC.min_sum_subset_convolution", "MSSC.low_space_convolution", "MSSC.convolution_with_witnesses", "MSSC.batched_convolution", "MSSC.streamed_convolution", "MSSC.batched_with_witnesses", "MSSC.quadratic_bit_convolution", "MSSC.blockwise_convolution", "MSSC.digit_convolution", "MSSC.quasilinear_convolution", "MSSC.linear_precision_convolution", "MSSC.additive_convolution", "MSSC.tradeoff_convolution"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KERNELS = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-ron", "con-leche"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sources():
    root = Path.cwd()
    modules = {}
    for p in sorted(root.rglob("*.lean")):
        rel = p.relative_to(root)
        if ".lake" in rel.parts or ".git" in rel.parts:
            continue
        require(not p.is_symlink() and p.is_file(), f"Invalid file {rel}")
        data = p.read_bytes()
        rows = data.decode("utf-8").splitlines()
        require(rows and rows[0] == "module", f"Missing module header in {rel}")
        require(len(rows) <= 10000, f"Too many lines in {rel}")
        key = ".".join(rel.with_suffix("").parts)
        text = "\n".join(rows)
        if key == "Challenge":
            require(len(rows) <= 1000 and len(data) <= 100*1024, "Challenge size")
            require(rows.count("  sorry") == len(THEOREMS), "Expected a placeholder per target")
            text = text.replace("\n  sorry\n", "\n")
        # A conservative text screen for this tree, in addition to proof replay.
        forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|"
                     r"ofReduceNat|implemented_by|extern|noncomputable|run_cmd|run_tac|"
                     r"opaque|elab|macro)\b|#eval|partial\s+def|trustCompiler")
        match = re.search(forbidden, text)
        require(not match, f"Review unexpected source in {rel} at {match}")
        for option in re.findall(r"set_option\s+([^\n]+)", text):
            require(re.fullmatch(r"autoImplicit false|cleanup\.letToHave false|exponentiation\.threshold \d+", option),
                    f"Review option {option} in {rel}")
        modules[key] = rel
    files = list(modules.values())
    deps = {}
    for start in range(0, len(files), 32):
        batch = files[start:start+32]
        result = subprocess.run(["lean", "--deps-json", *map(str, batch)], check=True,
                                text=True, capture_output=True)
        headers = json.loads(result.stdout.splitlines()[-1])["imports"]
        require(len(headers) == len(batch), "Incomplete header report")
        for file, h in zip(batch, headers):
            require(not h.get("errors") and h["result"]["isModule"], f"Lean header in {file}")
            key = ".".join(file.with_suffix("").parts)
            deps[key] = {x["module"] for x in h["result"]["imports"]} - {"Init"}
    require(deps["Challenge"] == {"Std"}, "Independent specification must import only Std")
    require(deps["Examples"] == {"Solution"}, "Test program imports only Solution")
    require(deps["Audit"] == {"Solution"}, "Proof audit must import only Solution")
    seen = set()
    queue = ["Solution"]
    while queue:
        name = queue.pop()
        if name in seen or name == "Std":
            continue
        require(name in deps and name not in ("Examples", "Audit", "Challenge"), f"Import {name}")
        seen.add(name)
        queue.extend(deps[name])
    require(seen == set(deps) - {"Examples", "Audit", "Challenge"}, "Unreachable source")
    require(not json.loads(Path("lake-manifest.json").read_text())["packages"], "Dependencies")
    cfg = json.loads(Path("comparator.json").read_text())
    require(cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution"
            and cfg["theorem_names"] == THEOREMS and not cfg.get("definition_names")
            and set(cfg["permitted_axioms"]) == AXIOMS, "Comparator configuration")
    stated = set(re.findall(r"^#check (\S+)$", Path("Audit.lean").read_text(), re.M))
    require(set(THEOREMS) <= stated, "Missing statement in Audit")
    print(f"Passed source checks for {len(deps)} modules including {len(seen)} proof modules.")


def audit(path):
    expected = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    text = Path(path).read_text()
    require(expected and set(THEOREMS) <= set(expected) and len(expected) == len(set(expected)), "Audit list")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)", text)
    require(sorted(name for name, _ in reports) == sorted(expected), "Incomplete audit")
    for name, terms in reports:
        used = {t.strip() for t in terms.split(",") if t.strip()}
        require(used <= AXIOMS, f"Unexpected axioms in {name} {used - AXIOMS}")
    print(f"Passed the axiom audit for {len(reports)} declarations.")


def comparator(path):
    result = json.loads(Path(path).read_text())
    require(result["judgement"] == "accepted", "Comparator rejected the proof")
    report = result["report"]
    require(report["config"]["theorem_names"] == THEOREMS, "Comparator theorem mismatch")
    for name in ("resolve_dependencies", "build_solution", "build_challenge",
                 "export_solution", "export_challenge", "compare_statements", "check_axioms"):
        require(report[name]["judgement"] == "success", f"Failed {name}")
    reports = report["kernel_reports"]
    require(KERNELS <= reports.keys(), "Missing kernel")
    for k, info in reports.items():
        require(info["judgement"] == "success", f"Failed {k}")
    print(f"Comparator accepted {', '.join(THEOREMS)} with {len(reports)} kernel reports.")
    print("Sandbox enabled" if result["sandboxed"] else "Local run without a sandbox")


if __name__ == "__main__":
    {"sources": sources, "audit": audit, "comparator": comparator}[sys.argv[1]](*sys.argv[2:])
