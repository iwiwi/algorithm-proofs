"""Optional round trip through the PDF text layer. Requires Poppler pdftotext."""
import ast
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
pdf = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "paper/main.pdf"
text = subprocess.check_output(["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"])
pages = [p.strip().splitlines() for p in text.decode().split("\f") if p.strip()]


def appendix(title):
    page, = [p for p in pages if " ".join(p[0].split()) == title]
    if not page[-1].strip().isdecimal():
        raise ValueError("missing page number")
    return "\n".join(page[1:-1])


# Compare the syntax trees without executing any text extracted from a PDF.
program = appendix("A Exhaustive checker in Python")
source = (root / "verify/bdd.py").read_text(encoding="ascii")
if ast.dump(ast.parse(program)) != ast.dump(ast.parse(source)):
    raise ValueError("printed program differs")
print("Printed checker matches the syntax tree of verify/bdd.py")

for letter, file in zip("BCDE", sorted((root / "data").glob("*.net")), strict=True):
    n, d = map(int, file.stem.split("-"))
    original = file.read_text(encoding="ascii").splitlines()
    m = sum(len(line.split()) for line in original)
    page = appendix(f"{letter} {n} wires, {d} layers, {m} comparators")
    _, table = page.split("Count")
    rows, counts = [], []
    for line in table.strip().splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0].isdecimal():
            if int(parts[0]) != len(rows) + 1:
                raise ValueError("layer number")
            rows.append(parts[1:-1])
            counts.append(int(parts[-1]))
        else:
            rows[-1].extend(parts)
    if list(map(len, rows)) != counts or len(rows) != d:
        raise ValueError("printed counts")
    if [" ".join(row) for row in rows] != original:
        raise ValueError(f"printed list differs from {file.name}")
    print(f"Appendix {letter} matches {file.name}, {d} layers, {m} comparators")
