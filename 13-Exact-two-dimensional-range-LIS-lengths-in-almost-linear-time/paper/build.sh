#!/usr/bin/env bash
# Build the paper using a standard pdfLaTeX installation.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
build=$(mktemp -d ./typeset.XXXXXXXX)
trap 'rm -rf -- "$build"' EXIT
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape \
    -output-directory="$build" main.tex >"$build/stdout" || {
      tail -n 40 "$build/stdout" >&2
      exit 1
    }
done
if grep -E 'Overfull|Missing character|LaTeX Warning|Package .* Warning|undefined references|multiply defined|Rerun to get' "$build/main.log"; then
  printf '%s\n' "Resolve the warnings before installing main.pdf." >&2
  exit 1
fi
cp -- "$build/main.pdf" main.pdf
printf '%s\n' "Built paper/main.pdf"
