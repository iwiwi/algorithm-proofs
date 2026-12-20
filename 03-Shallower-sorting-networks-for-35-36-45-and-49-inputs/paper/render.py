"""Generate the four illustrated appendices directly from the layer lists."""
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def columns(pairs):
    # Two disjoint vertical intervals may share a drawing column.
    groups = []
    for i, j in sorted(pairs):
        for group in groups:
            if group[-1][1] < i:
                group.append((i, j))
                break
        else:
            groups.append([(i, j)])
    return groups


def diagram(layers, n):
    blocks = [columns(layer) for layer in layers]
    width = 450
    height = {35: 322, 36: 322, 45: 234, 49: 214}[n]
    dy = height / (n - 1)
    pitch = (width - 11 * len(layers)) / sum(len(b) - 1 for b in blocks)
    radius = min(1.27, pitch * .335, dy * .24)
    print(r"\begin{tikzpicture}[x=1pt,y=-1pt,inner sep=0pt,outer sep=0pt,")
    print(r"font=\sffamily\fontsize{7}{8}\selectfont]")
    left = 0
    positions = []
    for t, block in enumerate(blocks, 1):
        right = left + 11 + pitch * (len(block) - 1)
        mid = (left + right) / 2
        if t % 2 == 0:
            print(rf"\fill[black!4] ({left:.3f},-4) rectangle ({right:.3f},{height+4});")
        print(rf"\node at ({mid:.3f},-11) {{{t}}};")
        for col, group in enumerate(block):
            positions.append((left + 5.5 + pitch * col, group))
        left = right
    for i in range(n):
        y = dy * i
        if i % 4 == 0 or i == n - 1:
            print(rf"\node[anchor=east] at (-4,{y:.3f}) {{{i}}};")
        print(rf"\draw[black!37,line width=.27pt] (0,{y:.3f}) -- ({width},{y:.3f});")
    for x, group in positions:
        for i, j in group:
            a, b = (f"({x:.3f},{dy*k:.3f})" for k in (i, j))
            print(rf"\draw[ink,line width=.47pt] {a} -- {b};")
            print(rf"\fill[ink] {a} circle ({radius:.3f}pt) {b} circle ({radius:.3f}pt);")
    print(r"\end{tikzpicture}")


def listing(layers, n):
    # Wide networks use two lines per layer, with a hanging indent.
    wide = n > 36
    font, leading, gap = (8.8, 9.1, 1.25) if wide else (8.22, 13.8, 1.7)
    print(r"\begingroup\par\offinterlineskip")
    print(r"\hrule height .65pt\vskip 3pt")
    print(r"\hbox to \linewidth{\footnotesize\itshape Layer\hskip 6pt"
          r"Comparators in parallel\hfil Count}")
    print(r"\vskip 3pt\hrule height .34pt\vskip 3pt")
    print(rf"\ttfamily\fontsize{{{font}}}{{{leading}}}\selectfont")
    for t, layer in enumerate(layers, 1):
        pairs = [f"{i},{j}" for i, j in layer]
        lines = [pairs[:12], pairs[12:]] if wide else [pairs]
        for k, line in enumerate(lines):
            print(r"\hbox to \linewidth{\strut")
            print(r"\hbox to 16pt{\hfil\normalfont\footnotesize "
                  + ("" if k else str(t)) + r"}\hskip 9pt%")
            if k:
                print(r"\hskip 2em%")
            print(" ".join(line) + r"\hfil\normalfont\footnotesize "
                  + ("" if k else str(len(pairs))) + "}")
        print(rf"\vskip {gap}pt")
    print(r"\vskip 2pt\hrule height .65pt\endgroup")


for n, depth in [(35, 15), (36, 15), (45, 17), (49, 18)]:
    file = DATA / f"{n}-{depth}.net"
    layers = [[tuple(map(int, s.split(","))) for s in line.split()]
              for line in file.read_text(encoding="ascii").splitlines()]
    count = sum(map(len, layers))
    print(rf"\clearpage\section{{{n} wires, {len(layers)} layers, {count} comparators}}"
          rf"\label{{net:{n}}}")
    print(r"\noindent\makebox[\linewidth][c]{%")
    diagram(layers, n)
    print(r"}\par\vspace{10pt}")
    listing(layers, n)
