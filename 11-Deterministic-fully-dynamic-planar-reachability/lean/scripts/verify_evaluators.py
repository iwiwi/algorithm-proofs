"""Check the native regression proofs, including agreement with RAM replies."""
from pathlib import Path
import re
import subprocess


def audit(module, namespace, main_theorem):
    src = Path("scripts", module + ".lean")
    code = src.read_text()
    names = [namespace + "." + n for n in re.findall(r"^theorem (\w+)", code, re.M)]
    if main_theorem not in names or len(names) != len(set(names)):
        raise RuntimeError(f"Invalid declaration inventory in {src}")
    for command in ["check", "print axioms"]:
        if names != re.findall(r"^#" + command + r" (\S+)$", code, re.M):
            raise RuntimeError(f"Check list incomplete in {src}")
    z = subprocess.run(["lake", "env", "lean", str(src)], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    log = Path("results", module + ".txt")
    log.write_text(z.stdout)
    z.check_returncode()
    lines = z.stdout.splitlines()
    if any(re.search(r"warning:|error[:(]|PANIC", line) for line in lines):
        raise RuntimeError(f"Unexpected diagnostics in {log}")
    reports, axioms = [], set()
    for line in lines:
        if line.startswith("'"):
            hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
            if not hit:
                raise RuntimeError(line)
            reports.append(hit[1])
            if hit[2]:
                axioms.update(hit[2].split(", "))
    if reports != names or axioms - {"propext", "Quot.sound", "Classical.choice"}:
        raise RuntimeError((module, reports, axioms))
    for name in names:
        if not any(s.startswith(name + " ") for s in lines):
            raise RuntimeError(f"Missing type of {name}")
    print(module, len(names), "types and axiom reports", sorted(axioms), flush=True)


if __name__ == "__main__":
    Path("results").mkdir(exist_ok=True)
    audit("TraceCheck", "TraceCheck", "TraceCheck.same_stream")
    audit("IndexedPoll", "IndexedPoll", "IndexedPoll.legal_answers")
