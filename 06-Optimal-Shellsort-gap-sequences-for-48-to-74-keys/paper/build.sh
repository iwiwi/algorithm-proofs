#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d "$PWD/.tex-XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
export TMPDIR="$out" TZ=UTC
for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
        -output-directory="$out" main.tex >"$out/main.stdout" || {
        tail -n 35 "$out/main.stdout"
        exit 1
    }
done
if grep -E 'undefined references|multiply defined|Rerun to get|Overfull|Missing character|LaTeX Warning|Package .* Warning' "$out/main.log"; then
    echo 'Typesetting warning. Inspect main.tex and the installed fonts.' >&2
    exit 1
fi
cp -- "$out/main.pdf" .
echo 'Built main.pdf'
