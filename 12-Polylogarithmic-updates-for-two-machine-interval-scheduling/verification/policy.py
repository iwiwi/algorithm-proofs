"""Run the available local checks from a pinned PalomarSubmission checkout."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

from replay import LEAN, ROOT, THEOREMS, require, scan

PIPELINE = "da3848c7ad9afbcc0b500209447885d2578bd38a"


def run(*args):
    return subprocess.check_output(args, text=True, cwd=LEAN).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pipeline", type=Path, help="Trusted PalomarSubmission checkout")
    parser.add_argument("--license-root", type=Path,
                        help="Directory containing the repository licence")
    parser.add_argument("--source-only", action="store_true",
                        help="Skip Lean calls and the core notation comparison")
    args = parser.parse_args()
    pin = args.pipeline.resolve()
    require(run("git", "-C", pin, "rev-parse", "HEAD") == PIPELINE,
            "Use the exact PalomarSubmission revision documented in the guide")
    require(not run("git", "-C", pin, "status", "--porcelain", "--untracked-files=no"),
            "The workflow checkout has tracked changes")
    sys.path.insert(0, str(pin))
    from scripts import submission_contract as contract, verify_submission as verify
    from scripts import verso_toolchains as verso

    scan()
    checks, issues = verify.inspect_lean_sources(ROOT)
    print(checks)
    require(not issues, "\n".join(map(str, issues)))
    config = verify.load_comparator_config(LEAN / "comparator.json")
    require(config["theorem_names"] == THEOREMS, "Unexpected declarations")
    data = contract.load_formalization_metadata(LEAN / "formalization.yaml")
    origin = contract.normalized_provenance(data)["result_origin"]
    print("Declared provenance", origin)
    require(origin == "source-based", "Unexpected result origin")
    license_root = args.license_root or (ROOT if (ROOT / "LICENSE").exists() else ROOT.parent)
    bundle = shutil.which("bundle")
    require(bundle, "Install the pinned workflow's Ruby dependencies first")
    license_file = verify.repository_license_file(license_root.resolve())
    license_id = verify.detect_spdx_identifier(license_file, Path(bundle))
    print("Licence", license_id)
    require(license_id == data["project"]["license"] == "Apache-2.0", "Licence mismatch")
    require(verify.manifest_packages(LEAN) == [], "Unexpected Lake dependency")
    toolchain = (LEAN / "lean-toolchain").read_text().strip()
    print("Verified toolchain", verify.supported_toolchain(toolchain))
    versions = verso.load_manifest()
    entry = verso.pinned_entry(toolchain, versions)
    require(entry is not None, "Missing renderer")
    require(verso.toolchain_tag(toolchain) in verso.window_tags(versions), "Outside rendering window")
    print("Renderer revision", entry["commit"])
    if args.source_only:
        return

    subprocess.run(["lake", "build", "Solution", "Challenge"], check=True, cwd=LEAN)
    prefix = Path(run("lake", "env", "lean", "--print-prefix")).resolve()
    sources = run("lake", "env", "lean", "--src-deps", "Challenge.lean").splitlines()
    deps = sorted({Path(x).resolve() if Path(x).is_absolute() else (LEAN / x).resolve()
                   for x in sources})
    require(deps and all(p.is_file() and p.is_relative_to(prefix) for p in deps),
            "Expected only built-in Lean imports")
    audit = verify.audit_challenge_sources(
        LEAN, checkout=ROOT, dependency_sources=deps, lean_prefix=prefix,
        allowlist={}, writable_directories=[LEAN / ".lake"])
    require(not audit["untrusted_sources"] and audit["trust_level"] == "high", audit)
    print("Challenge imports", audit)
    script = pin / "scripts" / "core_notation_audit.lean"
    names = [part for name in THEOREMS for part in ("theorem", name)]

    def signature(module):
        text = run("lake", "env", "lean", "-j2", "--run", script, module, *names)
        require([row["name"] for row in json.loads(text)] == THEOREMS, "Missing declaration")
        return text

    require(signature("Challenge") == signature("Solution"), "Core-notation signatures differ")
    print("The three core-notation signatures match.")


if __name__ == "__main__":
    main()
