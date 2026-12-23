"""Run structural checks and compare Lean's fully elaborated target types."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
allowed = {"propext", "Classical.choice", "Quot.sound"}
targets = [
    "Inv.RAM.exact_inversion_bound",
    "Inv.RAM.exact_word_inversion_bound",
    "Inv.RAM.division_free_inversion_bound",
    "Inv.RAM.multiplication_free_inversion_bound",
    "Inv.RAM.exact_word_inversion_vector",
    "Inv.RAM.multiplication_free_inversion_vector",
    "Inv.RAM.offline_rectangle_bound",
    "Inv.RAM.every_fixed_loss",
]


def require(value, message):
    if not value:
        raise SystemExit(message)


def command(*args):
    return subprocess.check_output(args, cwd=lean, text=True)


def contents():
    """Check the entire project, excluding only local Git and Lake state."""
    entries = []
    for folder, dirs, files in os.walk(root):
        here = Path(folder)
        dirs[:] = sorted(d for d in dirs if here / d not in {root / ".git", lean / ".lake"})
        for name in dirs + files:
            require(not (here / name).is_symlink(), f"Unexpected link at {here / name}")
        for name in sorted(files):
            path = here / name
            label = path.relative_to(root).as_posix()
            require(path.is_file() and re.fullmatch(r"[\w./-]+", label), f"Invalid file {label!r}")
            if label == "SHA256SUMS":
                continue
            data = path.read_bytes()
            entries.append((label, hashlib.sha256(data).hexdigest()))
            if path.suffix == ".md":
                for link in re.findall(r"\]\(([^)\s]+)\)", data.decode("utf-8")):
                    if link.startswith("https://"):
                        continue
                    target = (here / link.split("#")[0]).resolve()
                    require(target.is_relative_to(root) and target.is_file(),
                            f"Broken project link {link} in {label}")
    listing = "".join(f"{digest}  {label}\n" for label, digest in sorted(entries))
    require(listing.encode("utf-8") == (root / "SHA256SUMS").read_bytes(),
            "File list or checksums differ. Run sha256sum -c SHA256SUMS and check for extra files.")
    print(f"Verified {len(entries)} files, their SHA-256 checksums and local Markdown links.")


def sources():
    config = json.loads((lean / "comparator.json").read_text(encoding="utf-8"))
    require(config == {
        "challenge_module": "Challenge", "solution_module": "Fast.Main",
        "theorem_names": targets, "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    }, "Unexpected Comparator selection")
    manifest = json.loads((lean / "lake-manifest.json").read_text(encoding="utf-8"))
    for dep in manifest["packages"]:
        require(dep["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", dep["rev"])
                and re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", dep["url"]),
                f"Unpinned or unexpected dependency {dep['name']}")
    files = []
    for folder, dirs, names in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in {".lake", ".git"})
        for name in sorted(names):
            path = Path(folder) / name
            if path.suffix == ".lean":
                files.append(path)
    imports = {}
    lines = 0
    for start in range(0, len(files), 48):
        batch = files[start : start+48]
        results = json.loads(command("lean", "--deps-json", *batch))["imports"]
        for path, result in zip(batch, results, strict=True):
            require(not path.is_symlink(), f"Symlink at {path}")
            text = path.read_text(encoding="utf-8")
            height = text.count("\n") + int(not text.endswith("\n"))
            lines += height
            require(height <= 10_000, f"Over the source line limit at {path}")
            require(not result["errors"] and result["result"]["isModule"], f"Invalid header at {path}")
            if path.is_relative_to(lean):
                name = ".".join(path.relative_to(lean).with_suffix("").parts)
                imports[name] = {d["module"] for d in result["result"]["imports"]}
            if path == lean / "Challenge.lean":
                require(height <= 1000 and path.stat().st_size <= 100*1024, "Challenge too long")
                require(len(re.findall(r"(?m)^  sorry$", text)) == len(targets), "Unexpected holes")
                print(f"Challenge has {height} lines and {path.stat().st_size} bytes.")
            else:
                require(not re.search(
                    r"\b(sorry|admit|axiom|sorryAx|native_decide|ofReduceBool|ofReduceNat|unsafe)\b",
                    text), f"Check the proof source at {path}")
    require(imports["Challenge"] == {"Init", "Std"}, "Unexpected Challenge imports")
    seen = set()
    todo = ["Fast.Main"]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(imports.get(name, ()))
    external = seen.difference(imports)
    require("Challenge" not in seen and all(
        d in {"Init", "Std"} or d.startswith("Mathlib.") for d in external
    ), "Unexpected dependency in the solution import closure")
    print(f"Inspected {len(files)} Lean files and {lines} lines. "
          f"The solution reaches {len(seen)-len(external)} local modules.")


def proof():
    expected = re.findall(r"(?m)^#print axioms (\S+)$", (lean / "Audit.lean").read_text(encoding="utf-8"))
    report = command("lake", "env", "lean", "Audit.lean")
    print(report, end="")
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", report)
    require([name for name, _ in found] == expected and set(targets) <= set(expected),
            "Missing or unmatched axiom reports")
    for name, axioms in found:
        require({a.strip() for a in axioms.split(",")} <= allowed, f"Unexpected axiom for {name}")
    # Catch differences in auto-generated matchers before kernel export.
    program_definitions = ["Op.act", "Op.ok", "E.cost", "E.plain", "Code.plain",
                           "E.addShift", "Code.addShift", "E.plain._f", "Code.plain._f",
                           "E.addShift._f", "Code.addShift._f", "init", "start", "wr",
                           "planeColumn", "planeStart"]
    with tempfile.TemporaryDirectory(prefix="inversion-signatures-") as folder:
        source = Path(folder) / "Signatures.lean"

        def signatures(module):
            source.write_text(
                f"module\nimport {module}\nset_option pp.all true\n"
                + "".join(f"#check {name}\n" for name in targets)
                + "".join(f"#print Inv.RAM.{name}\n" for name in program_definitions)
                + "#print Inv.inversions\n#print Inv.inversionsEndingAt\n"
                + "#print Inv.Point\n#print Inv.Rectangle\n#print Inv.inRectangle\n", encoding="utf-8")
            result = command("lake", "env", "lean", source)
            require(all(name in result for name in targets), f"Missing type from {module}")
            return result

        require(signatures("Challenge") == signatures("Fast.Main"), "Statement types or machine definitions differ")
    print("All eight elaborated types agree. The audit found only permitted axioms.")


if __name__ == "__main__":
    if sys.argv[1:] == ["contents"]:
        contents()
    elif sys.argv[1:] == ["sources"]:
        sources()
    elif sys.argv[1:] == ["proof"]:
        proof()
    else:
        raise SystemExit("Use audit.py contents, audit.py sources or audit.py proof.")
