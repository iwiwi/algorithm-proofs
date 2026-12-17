#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
for name in main pooling uniform; do
  for pass in 1 2; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
      -output-directory="$out" "$name.tex" > "$out/$name.stdout" ||
      { tail -n 30 "$out/$name.stdout"; exit 1; }
  done
  if grep -E 'undefined references|multiply defined|Rerun to get|Overfull|Missing character' "$out/$name.log"; then
    echo "Check the typesetting of $name.tex" >&2
  fi
  cp "$out/$name.pdf" .
  echo "Built $name.pdf"
done
