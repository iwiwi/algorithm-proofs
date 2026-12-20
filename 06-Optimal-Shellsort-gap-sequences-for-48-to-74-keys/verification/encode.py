#!/usr/bin/env python3
"""Encode the 48-key interval stream as self-contained Lean source modules."""
import argparse
from pathlib import Path

# Matching alphabet and representation are in Intervals.lean.
ALPHABET = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ.-:+=^!/*?&<>()[]{}%$#_'
WIDTH = 16_384
STRANDS = 4
WINNER = sum(1 << (47-h) for h in (26, 9, 7, 4))
END = 1 << 46


def digits(rank, count):
    chars = []
    for _ in range(count):
        rank, d = divmod(rank, 85)
        chars.append(ALPHABET[d])
    if rank:
        raise ValueError("integer out of range")
    return ''.join(reversed(chars))


def lex_index(row):
    unused = (1 << 48)-1
    rank = 0
    for k, value in zip(range(48, 0, -1), row):
        bit = 1 << value
        if not unused & bit:
            raise ValueError("invalid permutation")
        rank = k*rank + (unused & (bit-1)).bit_count()
        unused ^= bit
    if unused:
        raise ValueError("incomplete permutation")
    return rank


def records(stream, starts, i, j):
    seen = {}
    lines = []
    parts = []
    for r in range(i, j):
        length = starts[r+1]-starts[r]
        b = length.bit_length()
        a = (length & -length).bit_length()-1
        if not (0 <= a < b <= 46 and length == (1 << b)-(1 << a)):
            raise ValueError("bad interval")
        row = stream[54*r+6:54*(r+1)]
        if row in seen:
            dist = r-seen[row]
            tail = ALPHABET[dist] if dist < 85 else ALPHABET[0] + digits(dist, 3)
            word = ALPHABET[b] + ALPHABET[a] + tail
        else:
            word = ALPHABET[a] + ALPHABET[b] + digits(lex_index(row), 32)
        seen[row] = r
        parts.append(word)
        if len(parts) == 4 or r+1 == j:
            lines.append(' '.join(parts))
            parts.clear()
    return '\n'.join(lines)


def block(k, stream, starts, i, j):
    source = 'Shellsort.Decode' if k < STRANDS else f'Shellsort.Blocks.B{k-STRANDS:02}'
    left, right = starts[i], starts[j]
    return f'''module

public import {source}

/- Generated from interval examples by verification/encode.py. -/
namespace Shellsort.Blocks
open Codes Sweep Parallel

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

private noncomputable def data{k} : List Nat × Row :=
  examples {j-i} {left} {right} r#"
{records(stream, starts, i, j)}
"#

public theorem block{k} : Covered {left} {right} := by
  exact check_sound {j-i} {left} {right} data{k}.2 data{k}.1 (by decide)
    (by decide +kernel)

end Shellsort.Blocks
'''


def join(terms):
    while len(terms) > 1:
        terms = [f'(Covered.join {terms[i]} {terms[i+1]})' if i+1 < len(terms)
                 else terms[i] for i in range(0, len(terms), 2)]
    return terms[0]


def emit(stream, dest):
    folder = dest / 'Shellsort'
    blocks = folder / 'Blocks'
    blocks.mkdir(parents=True, exist_ok=True)
    if len(stream) != 54 * 968547:
        raise ValueError("interval stream size")
    starts = [int.from_bytes(stream[i:i+6], 'little') for i in range(0, len(stream), 54)]
    count = len(starts)
    starts.append(END)
    pivot = starts.index(WINNER)
    if starts[0] or starts[pivot:pivot+3] != [WINNER, WINNER+1, WINNER+2]:
        raise ValueError("wrong boundaries")
    k = 0
    proofs = []
    for left, right, name in [(0, pivot, 'first'), (pivot+2, count, 'last')]:
        terms = []
        for i in range(left, right, WIDTH):
            j = min(i+WIDTH, right)
            (blocks / f'B{k:02}.lean').write_text(block(k, stream, starts, i, j))
            terms.append('block' + str(k))
            print(k, j-i, starts[i], starts[j], flush=True)
            k += 1
        proof = join(terms).replace(' (Covered.join', '\n    (Covered.join')
        proofs.append(f'theorem {name} : Covered {starts[left]} {starts[right]} :=\n  {proof}\n')
    imports = ''.join(f'public import Shellsort.Blocks.B{i:02}\n' for i in range(k-STRANDS, k))
    (folder / 'Cover.lean').write_text('module\n\n' + imports +
        '\n@[expose] public section\nnamespace Shellsort.Blocks\nopen Codes\n\n' +
        '\n'.join(proofs) + '\nend Shellsort.Blocks\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('intervals', type=Path)
    parser.add_argument('output', type=Path, help='destination outside the source tree')
    args = parser.parse_args()
    emit(args.intervals.read_bytes(), args.output)
