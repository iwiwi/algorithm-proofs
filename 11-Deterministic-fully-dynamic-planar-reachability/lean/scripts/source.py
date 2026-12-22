"""Audit the release inventory and the theorem reports emitted by Audit.lean."""
from pathlib import Path
import re
import sys


def check_sources():
    paths = set(Path("Reach").glob("*.lean"))
    files = paths | set(Path(".").glob("*.lean")) | set(Path("scripts").glob("*.lean"))
    imports = re.findall(r"^public import (.+)$", Path("Reach.lean").read_text(), re.M)
    if sorted(imports) != sorted("Reach." + f.stem for f in paths):
        raise ValueError("Library import inventory mismatch")
    reject = r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|unsafeCast|run_elab|run_tac|extern|partial)\b"
    for f in files:
        s = f.read_text()
        if not s.startswith("module\n"):
            raise ValueError((f, "missing module header"))
        if f == Path("Challenge.lean"):
            # The independent question is never imported into any proof.
            marker = "theorem checked : Statement := by\n  sorry\n\nend ContractAudit\n"
            if not s.endswith(marker):
                raise ValueError("Unexpected question or placeholder")
            s = s[:-len(marker)]
        if (m := re.search(reject, s)):
            raise ValueError((f, m[0]))
        for name in re.findall(r"^(?:public )?import (\S+)", s, re.M):
            if name not in ("Std", "Lean", "Reach") and not name.startswith("Reach."):
                raise ValueError((f, name))
            if name == "Lean" and f.name != "VerifyKernel.lean":
                raise ValueError((f, name))
    print("Audited", len(files), "source files,", len(paths), "library modules plus aggregate.")


def reports(p):
    src = Path("Audit.lean").read_text()
    names = re.findall(r"^#check (\S+)", src, re.M)
    out = Path(p).read_text()
    seen = []
    for line in out.splitlines():
        m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        if m:
            seen.append(m[1])
            if m[2] and set(m[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(line)
    if seen != names or "Reach.Model.verified_planar : Reach.Model.ExactPlanarRAM" not in out:
        raise ValueError("Incomplete audit")
    print("Checked", len(seen), "selected types and axiom reports.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    if len(sys.argv) == 1:
        check_sources()
    else:
        reports(sys.argv[1])
