#!/bin/sh
# Optional argument gives the output PDF path, relative to the caller.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
case "$#" in
    0) out="$here/main.pdf" ;;
    1) out="$1" ;;
    *) echo "usage: $0 [output.pdf]" >&2; exit 2 ;;
esac
case "$out" in
    *.pdf) ;;
    *) echo "output must have a .pdf suffix" >&2; exit 2 ;;
esac
work=$(mktemp -d "$here/.build-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
python3 -I -B "$here/render.py" > "$work/networks.tex"
cp "$here/main.tex" "$here/references.tex" "$here/../verify/bdd.py" "$work/"
(
    cd "$work"
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
            -file-line-error main.tex > console.txt || { tail -50 console.txt >&2; exit 1; }
    done
    if grep -E 'Overfull|Missing character|undefined|multiply defined|Rerun to get|LaTeX Warning|^Package .* Warning' main.log >&2; then
        echo "Review typesetting diagnostics." >&2
        exit 1
    fi
)
mv "$work/main.pdf" "$out"
echo "Wrote $out"
