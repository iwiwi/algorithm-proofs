"""Check the complete proof and compare every gate. No testing by sampling.

Run without arguments for the 23 new networks. --baseline checks all eight
reconstructions. --file N PATH substitutes a binary or text file for one of
the generated streams. All other widths are still checked.
"""
import argparse
import json
import hashlib
import struct

import check
from finite import ROOT, direct, grid, legal, require, seed, small_sorters
import generate
from structures import build, templates

PAIR = struct.Struct("<II")
TARGET = (100, 112, 128, 192, 200, 208, 224, 240, 512, 761, 768, 1024, 1536, 2048,
          3072, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288)
BASELINE = (761, 768, 1536, 3072, 8192, 16384, 262144, 524288)


def files(path, text):
    if text:
        with open(path, "rt", encoding="ascii") as inp:
            for line in inp:
                yield tuple(map(int, line.split()))
    else:
        with open(path, "rb") as inp:
            while buf := inp.read(1 << 18):
                yield from PAIR.iter_unpack(buf)


def verify(n, pairs, proof, length, depth, wanted):
    h = hashlib.sha256()
    pack = PAIR.pack
    buf = bytearray()
    heights = [0]*n
    count = 0
    for a, b in pairs:
        if not (type(a) is type(b) is int and 0 <= a < b < n):
            raise ValueError(("bad pair", n, count))
        if next(proof, None) != (a, b):
            raise ValueError(("list mismatch", n, count))
        heights[a] = heights[b] = max(heights[a], heights[b]) + 1
        count += 1
        buf += pack(a, b)
        if len(buf) == 1 << 16:
            h.update(buf)
            buf.clear()
    h.update(buf)
    require(next(proof, None) is None, "truncated", n)
    require((count, max(heights)) == (length, depth), "size or depth", n)
    require(h.hexdigest() == wanted, "digest", n)
    print("PASS", n, count, depth, wanted, flush=True)


def main(old, external, text):
    table = "reconstructed.txt" if old else "lists.txt"
    records = [s.split() for s in (ROOT / "data" / table).read_text().splitlines()]
    widths = BASELINE if old else TARGET
    require(tuple(int(rec[0]) for rec in records) == widths, "coverage")
    if external:
        require(int(external[0]) in widths, "width unavailable")
    check.audit()
    templates()
    lines = small_sorters()
    lines[128] = legal(128, list(map(tuple, json.loads(
        (check.ref if old else check.new).read_bytes())["nw"])))
    if not old:
        for n in (100, 112, 192, 200, 208, 240):
            lines[n] = grid(n)
        lines[224] = seed(14)
    expected = build(lines, old)
    for size, length, depth, wanted in records:
        n = int(size)
        if n <= 240 and not old and n != 128:
            require(direct(n)[1]["depth"] == int(depth), "metadata", n)
        if external and int(external[0]) == n:
            actual = files(external[1], text)
        else:
            actual = generate.network(n, old)
        verify(n, actual, expected(n), int(length), int(depth), wanted)
    print("Verified", len(records), "reconstructions" if old else "new networks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--file", nargs=2, metavar=("N", "PATH"))
    parser.add_argument("--text", action="store_true", help="read --file as decimal pairs")
    opts = parser.parse_args()
    if opts.text and not opts.file:
        parser.error("--text requires --file")
    main(opts.baseline, opts.file, opts.text)

