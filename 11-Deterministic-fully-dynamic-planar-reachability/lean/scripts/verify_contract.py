"""Compare isolated Lean printouts, then check the proof and its axiom lists."""
from pathlib import Path
import re
import subprocess


def run(stem, content):
    source = Path("results", stem + ".lean")
    source.write_text(content)
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    source.with_suffix(".txt").write_text(proc.stdout)
    proc.check_returncode()
    return proc.stdout


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    Path("results").mkdir(exist_ok=True)
    question = Path("Challenge.lean").read_text()
    answer = Path("Solution.lean").read_text()
    assert re.findall(r"^(?:public )?import (.*)", question, re.M) == ["Std"]
    assert re.findall(r"^(?:public )?import (.*)", answer, re.M) == ["Reach.Problem"]
    prefix = "namespace ContractAudit"
    question_body = question.split(prefix, 1)[1].split("/-- Deterministic exact online", 1)[0]
    answer_body = answer.split(prefix, 1)[1].split("/-! Connection", 1)[0]
    assert question_body == answer_body
    # Challenge contains its own copies of the two instruction alphabets.
    target = Path("Reach/Target.lean").read_text()
    for begin, end in [("inductive Ins", "abbrev Code"), ("inductive BOp", "def applyOp")]:
        assert target[target.index(begin):target.index(end)].strip() in question
    # The one expected placeholder is checked by source.py. This module
    # is built on its own and never imported by the answer.
    subprocess.run(["lake", "build", "Challenge"], check=True)
    decls = re.findall(r"^(?:abbrev|inductive|structure|def) (\w+)", question, re.M)
    printers = "set_option pp.fullNames true\n" + "".join(
        "#print " + ("Reach.Model." if n in {"BOp", "Ins"} else "ContractAudit.") + n + "\n"
        for n in decls) + "#check ContractAudit.checked\n"
    left = run("Question", "import Challenge\n" + printers)
    right = run("Answer", "import Solution\n" + printers)
    assert len(decls) == 21 and left == right, "Compare results/Question.txt and results/Answer.txt"
    print("Matched 21 printed declarations and the comparison target type.")

    names = ["ContractAudit." + n for n in re.findall(r"^theorem (\w+)", answer, re.M)]
    assert names and names[-1] == "ContractAudit.checked"
    output = run("Contract", "import Solution\n" + "".join(
        f"#check {name}\n#print axioms {name}\n" for name in names))
    assert "ContractAudit.checked : ContractAudit.Statement" in output.splitlines()
    seen, union = [], set()
    for line in output.splitlines():
        if line.startswith("'"):
            hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
            assert hit, line
            seen.append(hit[1])
            if hit[2]:
                union.update(hit[2].split(", "))
    assert names == seen, seen
    assert union <= {"propext", "Classical.choice", "Quot.sound"}, union
    for name in names:
        assert any(line.startswith((name + " ", name + ".{")) for line in output.splitlines()), name
    print("Checked", len(names), "contract types and axiom reports.", sorted(union))


if __name__ == "__main__":
    main()
