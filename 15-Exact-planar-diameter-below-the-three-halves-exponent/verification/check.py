"""Check the distribution, module headers and the five selected statements."""

from hashlib import sha256
from json import loads
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
paths = [p for p in ROOT.rglob("*") if not {".git", ".lake", "__pycache__"}.intersection(p.parts)]
assert not any(p.is_symlink() for p in paths)
files = sorted(p for p in paths if p.is_file())
manifest = ROOT / "SHA256SUMS"
expected = {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
            for p in files if p != manifest}
actual = {line[66:]: line[:64] for line in manifest.read_text().splitlines()}
assert actual == expected, "Distribution differs from SHA256SUMS"
targets = ["Diameter." + name + "_planar_diameter"
           for name in ("exact", "signed", "banded", "phased", "hub")]
config = loads((LEAN / "comparator.json").read_text())
assert config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
assert config["theorem_names"] == targets and not config["definition_names"]
assert config["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
challenge = LEAN / "Challenge.lean"
solution = (LEAN / "Solution.lean").read_text()
for name in targets:
    pattern = r"theorem\s+" + name.split(".")[-1] + r"\s*:(.*?)\s*:="
    def signature(src):
        terms = re.findall(pattern, src, re.S)
        assert len(terms) == 1, name
        return terms[0].split()
    assert signature(challenge.read_text()) == signature(solution), name

banned = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|"
                    r"trustCompiler|unsafe|implemented_by|extern|skipKernelTC)\b")
count = maximum = 0
for path in files:
    if path.suffix == ".md":
        for link in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if "://" not in link:
                assert (path.parent / link.split("#")[0]).exists(), link
    if path.suffix != ".lean":
        continue
    count += 1
    text = path.read_text()
    lines = len(text.splitlines())
    maximum = max(maximum, lines)
    assert lines <= 10000 and text.startswith("module\n"), path
    if path == challenge:
        assert lines <= 1000 and path.stat().st_size <= 100 * 1024
        assert re.findall(r"^(?:public )?import (.*)$", text, re.M) == ["Std"]
        assert banned.findall(text) == ["sorry"] * len(targets)
    else:
        assert not banned.search(text), path
        assert not re.search(r"\bimport\s+Challenge\b", text), path
print(f"{len(files)} files, {count} Lean modules, maximum {maximum} lines")
print("Checksums, local links, five signatures and source scan passed")
