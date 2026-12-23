#!/usr/bin/env bash
# Build with pdfLaTeX. The bibliography is included in main.tex.
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d ./tex-build.XXXXXXXX)
trap 'rm -rf -- "$out"' EXIT
export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -output-directory="$out" main.tex > "$out/stdout" ||
    { tail -n 40 "$out/stdout" >&2; exit 1; }
done
if grep -E 'undefined references|multiply defined|Rerun to get|Overfull|Missing character|LaTeX Warning|Package .* Warning' "$out/main.log"; then
  echo "Resolve the TeX warnings before replacing main.pdf" >&2
  exit 1
fi
cp "$out/main.pdf" main.pdf
echo "Built main.pdf"
