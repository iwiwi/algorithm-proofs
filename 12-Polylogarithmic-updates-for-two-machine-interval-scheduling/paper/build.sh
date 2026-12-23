#!/usr/bin/env bash
# Reproducible pdfLaTeX build, with all intermediates below the current directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d .paper.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -output-directory="$out" main.tex > "$out/stdout" ||
    { tail -n 45 "$out/stdout" >&2; exit 1; }
done
if grep -E 'undefined references|multiply defined|Rerun to get|Overfull|Missing character|LaTeX Warning|Package .* Warning|pdfTeX warning' "$out/main.log"; then
  echo "Resolve the warnings before replacing main.pdf" >&2
  exit 1
fi
cp "$out/main.pdf" main.pdf
echo "Built main.pdf"
