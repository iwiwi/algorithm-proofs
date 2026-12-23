"""Replay this project's proof in a fresh directory with Lean 4.37.0."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = ["Two.two_machines", "Two.execution_unique", "Two.dynamic_two_machines"]
KERNELS = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-ron", "con-leche"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def scan():
    """Extra source hygiene checks for this project's simple import syntax."""
    imports = {}
    lines = 0
    for source in sorted(ROOT.rglob("*.lean")):
        if ".lake" in source.relative_to(ROOT).parts:
            continue
        require(source.is_relative_to(LEAN) and not source.is_symlink(), source)
        name = ".".join(source.relative_to(LEAN).with_suffix("").parts)
        raw = source.read_bytes()
        text = raw.decode("utf-8")
        size = raw.count(b"\n") + int(not raw.endswith(b"\n"))
        require(text.startswith("module\n") and size <= 10_000, source)
        imports[name] = set(re.findall(r"^(?:(?:public|meta|private) )?import (\S+)", text, re.M))
        if name == "Challenge":
            require(size <= 1000 and len(raw) <= 100 * 1024, "Challenge too large")
            require(not imports[name], "Unexpected Challenge dependency")
            require(text.count(":= by sorry") == len(THEOREMS), "Unexpected placeholder count")
            text = text.replace(":= by sorry", "")
            print(f"Challenge has {size} lines and {len(raw)} bytes")
        else:
            lines += size
        disallowed = (r"\b(sorry\w*|admit|axiom|unsafe|noncomputable|native_decide|"
                      r"implemented_by|extern|set_option|run_tac|macro|elab)\b")
        require(not re.search(disallowed, text), f"Check proof source {name}")
    pending, reached = ["Solution"], set()
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            if name != "Std":
                pending.extend(imports[name])
    require(reached == set(imports).difference({"Audit", "Emit", "Challenge"}) | {"Std"},
            "Unexpected Solution imports or orphaned source")
    settings = json.loads((LEAN / "comparator.json").read_text())
    require(settings["challenge_module"] == "Challenge" and settings["solution_module"] == "Solution"
            and settings["theorem_names"] == THEOREMS and not settings["definition_names"]
            and set(settings["permitted_axioms"]) == ALLOWED, "Unexpected Comparator settings")
    require(json.loads((LEAN / "lake-manifest.json").read_text())["packages"] == [],
            "Unexpected Lake packages")
    print(f"Checked {len(imports)} Lean files, {lines} lines outside Challenge")


def audit_output(text):
    names = re.findall(r"^#print axioms (\S+)$", (LEAN / "Audit.lean").read_text(), re.M)
    require(set(THEOREMS + ["Two.scheduler", "Two.Ordered.implemented",
                            "Two.Ordered.Driver.verified", "Two.Block.table_length",
                            "Two.Block.join_eq", "Two.Block.resume", "Two.Block.maximum",
                            "Two.RAM.implemented", "Two.RAM.executable",
                            "Two.RAM.Executes.replay", "Two.listing_linear",
                            "Two.Label.Rope.joined", "Two.Output.visits_bound"]) == set(names), "Missing audit target")
    actual = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
    require([name for name, _ in actual] == names, "Incomplete Lean audit")
    for name, axioms in actual:
        require(set(axioms.split(", ")) <= ALLOWED, f"Unexpected axiom in {name}")


def comparator_report(data, sandbox):
    print("Comparator", data.get("judgement"), "sandboxed", data.get("sandboxed"))
    require(data.get("sandboxed") is sandbox, "Unexpected isolation mode")
    require(data.get("judgement") == "accepted", "Comparator did not accept the proof")
    report = data["report"]
    for stage in ("resolve_dependencies", "build_challenge", "build_solution",
                  "export_challenge", "export_solution", "compare_statements", "check_axioms"):
        require(report[stage]["judgement"] == "success", f"Failure in {stage}")
    kernels = report["kernel_reports"]
    require(KERNELS == set(kernels), "Unexpected set of kernels for this toolchain")
    for name, result in sorted(kernels.items()):
        print(name, result["judgement"])
        require(result["judgement"] == "success", f"Kernel failure in {name}")


def replay(directory, args):
    project = directory / "lean"
    shutil.copytree(LEAN, project, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
    lock = (project / "lake-manifest.json").read_bytes()
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    env["TMPDIR"] = str(directory)
    threads = env["LEAN_NUM_THREADS"]

    def run(*command, capture=False):
        print("+", *command, flush=True)
        result = subprocess.run(command, cwd=project, env=env, text=True,
                                stdout=subprocess.PIPE if capture else None)
        if result.returncode and result.stdout:
            print(result.stdout)
        result.check_returncode()
        return result.stdout

    version = run("lake", "env", "lean", "--version", capture=True)
    print(version.strip())
    require("version 4.37.0," in version, "Use the pinned Lean release")
    run("lake", "build")
    run("lake", "build", "Challenge")
    audit = run("lake", "env", "lean", "-j" + threads, "Audit.lean", capture=True)
    print(audit)
    audit_output(audit)
    run("lake", "env", "leanchecker", "--fresh", "Solution")
    if not args.kernel_only:
        flags = ["--paranoid", "--json"]
        if args.no_sandbox:
            flags.append("--inadvisably-no-sandbox")
        output = run("lake", "comparator", *flags, capture=True)
        comparator_report(json.loads(output), not args.no_sandbox)
    require(lock == (project / "lake-manifest.json").read_bytes(), "Lake changed the manifest")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan-only", action="store_true", help="Only run source checks")
    modes.add_argument("--kernel-only", action="store_true", help="Skip Comparator after Lean replay")
    modes.add_argument("--no-sandbox", action="store_true",
                       help="Disable Comparator isolation. Use only with reviewed, trusted code.")
    args = parser.parse_args()
    scan()
    if not args.scan_only:
        with tempfile.TemporaryDirectory(prefix="two-replay-", dir=os.environ.get("TMPDIR", ROOT)) as d:
            replay(Path(d), args)


if __name__ == "__main__":
    main()
