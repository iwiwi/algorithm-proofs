#!/bin/sh
# Run from any directory. The Python programs themselves need only the data.
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
bdd=$(python3 -I -B verify/bdd.py)
images=$(python3 -I -B verify/images.py)
printf '%s\n%s\n' "$bdd" "$images" | diff -u verify/expected.txt -
printf '%s\n%s\n' "$bdd" "$images"
echo "Both exhaustive checks passed for all four networks."
