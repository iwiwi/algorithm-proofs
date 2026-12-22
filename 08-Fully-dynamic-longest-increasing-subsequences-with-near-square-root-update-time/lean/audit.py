"""Check every named project theorem and definition with Lean's #print axioms.

Use the pinned environment. The script also rejects declarations outside
our simple single-line declaration convention if they are not enumerated.
No reliance on Lean evaluation for the validity of any theorem.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ROOT / "DynamicLIS"
SOURCES = sorted(MODULES.rglob("*.lean")) + [ROOT / "DynamicLIS.lean", ROOT / "Solution.lean"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(paths):
    # Sources use regular Lean namespaces. Remove comments for the inventory.
    names = []
    found = []
    for path in paths:
        text = path.read_text()
        if not text.startswith("module\n") or len(text.splitlines())>10000:
            raise ValueError("module or line count: " + str(path))
        src = re.sub(r"/-.*?-/", lambda m: "\n"*m.group().count("\n"), text, flags=re.S)
        src = re.sub(r"--[^\n]*", "", src)
        bad = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by|sorryAx|ofReduceBool|macro|elab|run_tac|partial\s+def|opaque)\b", src)
        if bad:
            raise ValueError(f"forbidden declaration or tactic in {path}: {bad.group()}")
        ns = []
        for number, raw in enumerate(src.splitlines(), 1):
            line = raw.strip()
            if line.startswith("namespace "):
                ns.append(line.split()[1])
            elif line.startswith("end "):
                if ns.pop() != line.split()[1]:
                    raise ValueError(f"check namespace in {path}:{number}")
            decl = re.match(r"^(?:@\[.*?\]\s+)*(?:public\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+(\S+)",line)
            if decl:
                kind,name = decl.groups()
                name = ".".join(ns+[name])
                names.append((name,kind))
                found.append(f"{name}  {kind}  {path.relative_to(ROOT)}:{number}")
            elif re.search(r"\b(?:theorem|lemma|def|abbrev|structure|inductive)\b",line):
                raise ValueError(f"unrecognized declaration {path}:{number}: {line}")
        if ns:
            raise ValueError(f"namespace not closed in {path}")
    if len(set(n for n,k in names)) != len(names):
        raise ValueError("duplicate names in declaration inventory")
    return names,found


def reports(s, names):
    records = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", s)
    if [name for name,_ in records] != names or not names:
        raise ValueError("incomplete axiom output")
    used = {a.strip() for _,terms in records for a in terms.split(",") if a.strip()}
    if not used <= ALLOWED:
        raise ValueError("unexpected axioms " + str(used - ALLOWED))


def statement():
    # Check the separate statement file as text. Comparator independently
    # compares the elaborated types, dependencies and proof closure.
    c = (ROOT / "Challenge.lean").read_text()
    if len(c.splitlines()) > 1000 or len(c.encode()) > 100 * 1024:
        raise ValueError("Challenge size")
    if not c.startswith("module\n\npublic import Std\n"):
        raise ValueError("Challenge header")
    prefix = "/-- The reported number"
    boundary = "/-- One layout and one constant"
    body = c[c.index(prefix):c.index(boundary)]
    model = (MODULES / "Model.lean").read_text()
    if model[model.index(prefix):model.rindex("end RAM")] != body:
        raise ValueError("numeric definitions differ")
    sol = (ROOT / "Solution.lean").read_text()
    ty = c[c.index(boundary):c.index("\n  sorry\n")]
    if sol[sol.index(boundary):sol.rindex(" := by")+6] != ty:
        raise ValueError("statement differs")
    tokens = re.findall(r"\b(?:sorry|admit|axiom|unsafe|opaque|native_decide|sorryAx)\b", c)
    if tokens != ["sorry"]:
        raise ValueError("unexpected statement holes")
    print("PASS independent statement source and shared numeric definitions")


def main():
    statement()
    out = ROOT / ".lake" / "reports"
    out.mkdir(parents=True, exist_ok=True)
    names, inventory = declarations(SOURCES)
    declarations([ROOT/"RamDriver.lean"])
    key = "DynamicLIS.Square.RAM.exact_dynamic_lis"
    if (key,"theorem") not in names:
        raise ValueError("missing main theorem")
    (out/"inventory.txt").write_text("\n".join(inventory)+"\n")
    ax = out/"Axioms.lean"
    ax.write_text("module\n\nimport DynamicLIS\nimport Solution\n\n" +
                  "".join(f"#print axioms {name}\n" for name,_ in names))
    for path in (ROOT/"Audit.lean", ax):
        selected = re.findall(r"^#print axioms (\S+)", path.read_text(), re.M)
        if key not in selected or "DynamicLIS.Square.RAM.uniform_dynamic_lis" not in selected:
            raise ValueError("missing theorem check")
        log = out / (path.stem + ".txt")
        result = subprocess.run(["lake","env","lean","-DwarningAsError=true",
                                 str(path.relative_to(ROOT))], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log.write_text(result.stdout)
        if result.returncode:
            print(result.stdout[-1800:])
            sys.exit("check failed: see " + str(log.relative_to(ROOT)))
        reports(result.stdout, selected)
        if path.stem=="Audit":
            print("\n".join(result.stdout.splitlines()[-8:]))
        print(f"PASS {len(selected)} checks in {path.name}")
    print(sum(k in ("theorem","lemma") for _,k in names), "theorems and lemmas")
    print("Reports are in .lake/reports")


if __name__ == "__main__":
    main()
