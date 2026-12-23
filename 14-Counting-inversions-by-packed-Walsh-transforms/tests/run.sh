#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work="$(mktemp -d "${TMPDIR:-.}/inv-tests.XXXXXXXX")"
trap 'rm -f -- "$work"/{program.tree,fast.tree,geometry.tree,words.tree,arith.tree,product.tree,program.inc,vector.inc,vector.tree,check}; rmdir -- "$work"' EXIT
(cd lean && lake env lean --run ../tests/EmitProgram.lean) > "$work/program.tree"
python3 -B tests/translate.py < "$work/program.tree" > "$work/program.inc"
(cd lean && lake env lean --run ../tests/EmitProgram.lean vector) > "$work/vector.tree"
python3 -B tests/translate.py < "$work/vector.tree" > "$work/vector.inc"
"${CXX:-c++}" -std=c++20 -O2 -Wall -Wextra -I"$work" tests/check.cpp -o "$work/check"
"$work/check"
(cd lean && lake env lean --run ../tests/EmitProgram.lean fast) > "$work/fast.tree"
python3 -B tests/check_fast.py "$work/fast.tree" "$@"
(cd lean && lake env lean --run ../tests/EmitProgram.lean words) > "$work/words.tree"
python3 -B tests/check_words.py "$work/words.tree" "$@"
(cd lean && lake env lean --run ../tests/EmitProgram.lean geometry) > "$work/geometry.tree"
python3 -B tests/check_rectangles.py "$work/geometry.tree" "$work/words.tree"
(cd lean && lake env lean --run ../tests/EmitProgram.lean arithmetic) > "$work/arith.tree"
python3 -B tests/check_arithmetic.py "$work/arith.tree"
(cd lean && lake env lean --run ../tests/EmitProgram.lean product) > "$work/product.tree"
python3 -B tests/check_product.py "$work/product.tree"
python3 -B tests/check_walsh.py
python3 -B tests/check_commutator.py
python3 -B tests/check_selector.py
python3 -B tests/packed_reference.py --maxn 9
python3 -B tests/check_vector.py
